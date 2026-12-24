# Choreographies

A choreography describes a multiparty protocol from a global viewpoint, as one program in which each
action is located at a party and each communication names its sender and receiver; endpoint
projection derives the program of each party. The library follows the choreographic programming of
[Cruz-Filipe, Montesi and Peressotti](https://doi.org/10.1007/s10817-023-09665-3) and
[Montesi](https://doi.org/10.1017/9781108981491), states its projection theorems as statistical,
concurrent and universally composable (UC) emulations, and covers classical and quantum parties,
networks scheduled by the adversary, information-flow labels in the sense of [Acay, Gancher, Recto
and Myers](https://doi.org/10.1109/CSF61375.2024.00021), and multiparty session types.

## Main results

For every choreography over an instrument monad whose local actions on disjoint footprints commute,
the distributed system of its projected parties behind an adversarial router is observationally
equal to the concurrent execution of the choreography
([`distSys_obsEq_concSys`](InstrChoreoConc.lean)); over probabilistic computations this is a
realization at distance 0 ([`cDistSys_realizes_conc`](InstrChoreoConcInst.lean)), and over quantum
subinstruments a step equivalence of quantum reactive systems
([`qDistSys_stepEq_conc`](InstrChoreoConcInst.lean)). The projected parties form a network of the
simple UC model of [Canetti, Cohen and Lindell](https://doi.org/10.1007/978-3-662-48000-7_1) at
every event ([`cDistSys_realizes_projNetF`](SUCNetworkFull.lean)), and security in that model
implies UC security ([`suc_implies_uc`](SUCtoUC.lean)). For a choreography with labelled data whose
erasure is well typed and synchronized, the concurrent ideal execution realizes the sequential one
at distance 0 under every static attack
([`conc_ideal_realizes_seq`](Concurrent/ChoreoIdealSync.lean)), and the asynchronous execution with
malicious parties realizes the real execution with one-step communication
([`conc_realizes_real_mal`](Concurrent/ChoreoRealInvMal.lean)).

## The language

A broadcast choreography ([`BroadcastChor`](Basic.lean)) is a free monad of local computations whose
results every party learns; a point-to-point choreography ([`Chor`](PointToPoint.lean)) adds a
communication that only its receiver learns, and every broadcast choreography is one
([`BroadcastChor.toChor_denote`](PointToPoint.lean)). Projection to interaction trees with a visible
event at each barrier ([`BroadcastChor.flattenAll_projectITreeN_eq_denote`](EPP.lean)) has
statistical distance 0 from the centralised semantics at every party
([`epp_sdist_zero`](EPPCorrectness.lean)), so a bound between the centralised semantics and an ideal
functionality transfers to concurrent UC emulation ([`epp_uc_from_sdist`](EPPCorrectness.lean)).
Point-to-point projection is correct for choreographies without point-to-point communication
([`Chor.flattenAll_bcastOnly_eq_denote`](PointToPointEPP.lean)), with the one-step rules of a
communication for its participants and its bystanders
([`Chor.projectFor_comm_bystander`](PointToPointEPP.lean)). A broadcast choreography is a free monad
on a container ([`toFreeM_ofFreeM`](ContainerChor.lean)), and containers are Mathlib's polynomial
functors ([`Container.toPFunctor_ofPFunctor`](ContainerPFunctor.lean),
[`Container.FreeM.equivPFunctorFreeM`](PFunctorFreeM.lean)); the catalogue of containers for
stateful, probabilistic and oracle effects is [`UnifiedContainer`](../UnifiedContainer.lean).
In categorical form, the denotation, the projection and the flattening of interaction trees are
monad morphisms whose triangle commutes ([`epp_triangle`](CategoricalEPP.lean)), and the projection
preserves UC security through it ([`epp_security_categorical`](CategoricalEPP.lean)). Simulators
form the category of responsive strategies of [Xia et al.](https://doi.org/10.1145/3371119) with a
double-categorical structure in which vertical composition of squares adds the bounds
([`square_vcomp`](StratCategory.lean)). A choreography within `ε` of an ideal functionality,
compiled to a local protocol within `δ` of its projection, UC-emulates the functionality at `δ + ε`
([`choreographic_approximate_compilation`](StratCategory.lean)); with two parties compiled
separately the error is the larger compilation error plus `ε`
([`multiparty_approximate_uc`](StratCategory.lean)). The broadcast handler is a morphism of UC
monads ([`bcastDenote_ofFreeM_eq_denote`](EPPMorphism.lean)), an instance of the pullback of a UC
monad along a handler of an effect signature
([`pullbackSdist_triangle`](../UCMonad/AlgebraicEffectsToUCMonad.lean)); protocols over two event
signatures compose in parallel at the larger of their bounds
([`sdistITreeN_sum_par`](../UCMonad/SumEventSig.lean)), and resolving renamed events is resolving
the original events with the pulled-back handler
([`mapEvents_flattenAll`](../CompilerSecurity/EventSum.lean)).

## Atomic actions

[The atomic container](Atomic.lean) has the operations send, receive, broadcast and a local
operation ([`ChoreoOp`](Atomic/Op.lean)), interpreted in any monad by a centralised handler
([`centralisedHandler_bind`](Atomic/Centralised.lean)), and per party by the projection
[`projectAt`](Atomic/Project.lean), which is a monad morphism
([`projectAt_bind`](Atomic/Correctness.lean)); with per-pair FIFO channels, the projection at the
active party of an operation performs the action of the centralised execution
([`opHandler_at_active_eq`](Atomic/CorrectnessChannels.lean)), and the scheduler that follows the
active parties recovers the centralised execution exactly
([`scheduledHandler_eq_central`](Atomic/Scheduler.lean),
[`chorEPP_eq_scheduled`](Atomic/Morphism.lean),
[`chorEPP_runOutput_eq_scheduled`](Atomic/RunOutput.lean)).Broadcast choreographies embed into atomic ones
([`BroadcastChor.toChoreoProg`](Atomic/LegacyBridge.lean)).

## Channel capabilities

A capability names the powers of the adversary on a wire, reading, dropping and tampering, ordered
as a lattice ([`ChannelCap.sup_eq_join`](ChannelCospan.lean)); the network handler of a capability
composes with the choreography handler, and the secure capability yields the ideal secure channel of
[Canetti and Krawczyk](https://doi.org/10.1007/3-540-46035-7_22)
([`secure_netHandler_eq_sc_ideal`](ChannelCap.lean), with the ideal authenticated and secure
channels [`auth_gameEq`](../SecureChannel/Auth.lean) and
[`sc_from_aead`](../SecureChannel/SC.lean), and key exchange with AEAD giving a secure channel,
[`ke_aead_to_sc`](../SecureChannel/KEtoSC.lean)). A channel realization is a UC emulation that moves
a protocol from a weaker to a stronger channel ([`channelUC_of_realization`](ChannelCapUC.lean),
over opaque leakage [`channelUC_of_realization_opaque`](ChannelCapUCGeneral.lean), concurrently
[`channelUC_of_realization_itree`](ChannelCapITree.lean)). Reading is closed by encryption and
tampering by authentication ([`read_closable`](ChannelCapUC.lean),
[`tamper_closable`](ChannelCapUC.lean)); with a capture edge in the interaction tree, encryption
secure in the IND-CPA game ([`INDCPA_Advantage`](../Games/INDCPA.lean)) realizes the secure channel
from the authenticated one with a concrete per-environment bound
([`read_confidentiality_realization`](ChannelCapReadConfidentiality.lean)), whose reduction has a
time bound ([`readConfReduction.tree.timeBound_timed`](ChannelCapReadConfidentialityTimed.lean)). No
realization between named levels lowers the drop power
([`no_named_realization_lowers_drop`](ChannelCapDropResidual.lean)). The Signal Double Ratchet
realizes the secure channel from the authenticated one
([`doubleratchet_channel_realization`](ChannelCapDoubleRatchet.lean)). Channels between parties are
decorated cospans, and a chain is as weak as its weakest segment
([`ChannelCospan.weakest_link_left`](ChannelCospan.lean)).

## Concurrent choreographies with labels

The [concurrent choreographies](Concurrent/README.md) mechanize Acay et al.: labels with a trust
order, a source language with noninterference, choreographies over real and idealized hosts with
their asynchronous, ideal and real semantics, synchronization, label-aware channels, time
certificates of the simulators, and the two links of the main results. Schedules related by swaps of
independent events give the same run, as in the trace theory of
[Mazurkiewicz](https://doi.org/10.1007/3-540-17906-2_30) ([`exec_eq_of_proj`](SchedSwap.lean)), and
in a persistent commutative control system any two schedules ending at a terminal state do, after
[Keller](https://doi.org/10.1145/360248.360251) ([`exec_eq_of_lswapEq`](SchedKeller.lean),
[`exec_eq_of_terminal`](SchedKellerTerminal.lean)).

## Choreographies over an instrument monad

A choreography over a monad enriched over pointed ω-cpos, with local actions placed on footprints,
is parametric in its notion of computation ([`IChor`](InstrChoreo.lean)); placed actions on disjoint
footprints commute ([`InstrSig.place_comm_bind`](InstrChoreo.lean)), and the first activation of the
network of projected parties is the centralised run ([`projNetH_run`](InstrChoreo.lean)). Broadcast
and point-to-point choreographies are instances at probabilistic computations
([`epp_sdist_zero_of_instr`](InstrChoreoClassical.lean), [`chorProjNetH_run`](InstrChoreoP2P.lean)),
and quantum choreographies at subinstruments ([`projNet_stepEq_of_instr`](InstrChoreoQuantum.lean)).
The concurrent form adds an adversarial router and the main theorem above; every event preserves
linear ownership of footprints ([`ownedR_step`](InstrChoreoConc.lean)), schedules are equivalent up
to swaps of independent events, deliveries and adversary events included
([`concSys_exec_swapEq_ext`](InstrChoreoConcIndep.lean)), the projection theorem holds with
tampering ([`distSysT_obsEq_concSysT`](InstrChoreoConcSched.lean)), and every schedule of steps and
deliveries ending at a terminal shape gives the stores of the centralised run
([`concSys_sched_terminal`](InstrChoreoConcKeller.lean)).

A step relation at grade `ε` over a monad with a graded relational lifting
([`RelQ0LiftR`](../../Relational/RelationalQ0Rel.lean)) relates the views after `n` activations at
grade `n * ε`, and over probabilistic computations gives realization at `rounds * ε`
([`realizes_of_stepRelG`](InstrChoreoConcGraded.lean)); on interaction trees the grade is the
concurrent advantage ([`concurrent_advantage_le_grade`](../Bridges/XDijkstra/XRelQ0ITreeN.lean)).
The joint quantum lifting ([`qJointLift`](../Bridges/IrisBridge/RelationalQ0QuantumRel.lean)) fails
the diagonal law ([`not_qJointLift_qfail_self`](InstrChoreoConcGradedQuantum.lean)); the lifting on
subinstruments satisfies it and bounds outcome measures of the views by `n * ε`
([`outcomeMeasure_viewH_le_of_stepRelG`](InstrChoreoConcGradedQuantum.lean)).

## Quantum choreographies

[Quantum choreographies](Quantum/README.md) share a register of named qubits with linear ownership;
the projected parties are step-equivalent to the centralised semantics and emulate it at distance 0
([`projNet_emulatesΩ`](Quantum/QProject.lean)), with teleportation, a BB84 round and the quantum
one-time pad over an insecure channel as instances.

## Networks and UC bridges

A reactive system over a monad run for `k` activations is a bounded interaction tree whose events
ask the environment for inputs and hand it outputs ([`flattenAll_runTreeH`](NetITree.lean));
observational equality gives concurrent emulation at distance 0 for every environment
([`emulatesG_of_obsEqH`](NetITree.lean)), and the same holds for party programs
([`UCEmulatesConcurrentStateful_of_realizes`](../Bridges/PartyITree.lean)). The SUC network has a
router that holds every message and an adversary that schedules delivery; the distributed system of
the projections is observationally equal to it ([`distFrag_obsEq_projNet`](SUCNetwork.lean)). SUC
emulation implies UC emulation, where each message travels by an instance of the authenticated
channel ([`SUCEmulates.toUC`](SUCtoUC.lean)), and its absorbing simulator
[`absorbSim`](SUCtoUC.lean) has a [time certificate](SUCtoUCTimed.lean). Networks of bounded party
trees interleave under a scheduler into one tree, which runs as their SUC network
([`flattenAll_interleave_init_eq_sucSys`](../UCMonad/ITreeInterleave.lean)), and SUC emulation by
such a network gives UC emulation ([`treePartyO_suc_implies_uc`](SUCInterleave.lean)). Game bounds
lift to concurrent UC by instance search
([`ucEmulatesConcurrent_of_UCFromGameConcurrent`](../UCFromGameConcurrent.lean),
[`ucEmulatesConcurrentCSim_of_UCFromConcurrentDistC`](../UCFromGameConcurrentDistC.lean)) over the
per-environment concrete distance, which is transitive
([`UCEmulatesConcurrentCSim_trans`](../UCMonad/ConcurrentDistC.lean)); concurrent emulation against
strategies specialises to one-shot emulation
([`UCEmulates_of_UCEmulatesConcurrentK`](../UCMonad/StrategyToConcurrent.lean)), and round-indexed
computations embed in interaction trees ([`sdistITreeN_ofRoundM`](../UCMonad/ITreeNInstance.lean)).

## Session types

[Session types](Session/README.md) project atomic choreographies to multiparty local protocols with
the consistency of [Multris](https://doi.org/10.1145/3689762); matched choreographies are deadlock
free synchronously and asynchronously ([`linearL_aconsistent`](Session/AsyncBlockConsistency.lean)),
and the examples check the message flow of key exchanges, oblivious transfer and MLS against their
transcripts.

## Open choreographies

In an open choreography a communication is an output to the adversary and an input from it; its
projection to a flow description is trace equivalent to the system of projected role sessions
([`OChor.sys_traceEq`](Concurrent/OpenChoreo.lean), described with the [concurrent
choreographies](Concurrent/README.md)).

## Examples

The coin toss and the one-time pad have the ideal functionality as their centralised semantics
([`coinTossChor_denote_eq_ideal`](CoinToss.lean), [`otp_epp_uc`](OTP.lean), with
[`otp_uc_secure`](../../Examples/OTP_UC.lean)); so does oblivious transfer as a point-to-point
choreography ([`otChor_is_ideal`](ObliviousTransfer.lean)). The Pedersen commitment, dual-mode
oblivious transfer and Yao's garbled circuits are choreographies whose centralised semantics is the
protocol of their security proofs ([`pedersenCommitChor_denote_eq`](PedersenChor.lean),
[`dualOTChor_denote_eq`](DualModeOTChor.lean),
[`garbledCircuits_epp_sdist_zero`](GarbledCircuitsChor.lean)); each example, Privacy Pass included,
also has an atomic form ([`coinTossChorAtomic`](CoinTossAtomic.lean),
[`otpChorAtomic`](OTPAtomic.lean), [`chorAtomic`](ObliviousTransferAtomic.lean),
[`pedersenChorAtomic`](PedersenChorAtomic.lean), [`chorAtomic`](DualModeOTChorAtomic.lean),
[`chorAtomic`](GarbledCircuitsChorAtomic.lean), [`chorAtomic`](PrivacyPassChorAtomic.lean)).

## Privacy Pass and TLS

Privacy Pass token issuance over a verifiable oblivious PRF
([`PrivacyPassParams`](../PrivacyPass/Dependencies.lean)) yields tokens that verify
([`issue_correct`](../PrivacyPass/Scheme.lean)), and issuance is a broadcast choreography whose
projection has distance 0 from its issuance run
([`privacyPass_epp_sdist_zero`](PrivacyPassChor.lean)). Over Diffie-Hellman, HKDF, AEAD and
signatures ([`TLSDependencies`](../TLS/Dependencies.lean)), the TLS 1.3 handshake bounds every
distinguisher by the HKDF advantages of explicit reductions
([`tls_advantage_bound`](../TLS/Security.lean)); client and server agree on the session key
([`tls_twosided_agree`](../TLS/TwoSided.lean)); as a choreography ([`tlsChor`](TLSChor.lean)) its
two-sided view is within the extract and expand advantages of the ideal view
([`tls_twosided_sdist_bound`](TLSChorAtomic.lean)). TLS with AEAD realizes the ideal key exchange
and the secure channel ([`tls_realizes_fke`](../KeyExchange/TLSBridge.lean),
[`tls_to_secure_channel`](../KeyExchange/TLSBridge.lean), with
[`ke_uc_from_advantage`](../KeyExchange/FKE.lean)), and so the secure channel from the authenticated
one ([`tls_channel_realization`](ChannelCapTLS.lean)).
