# Session types

Multiparty session types for the atomic choreographies of the [choreography library](../README.md).

Local protocols with synchronous steps carry the multiparty consistency of
[Multris](https://doi.org/10.1145/3689762), which generalises the binary protocols of
[Actris](https://doi.org/10.1145/3371074); a consistent assignment is deadlock free
([`Consistent.deadlock_free`](Multiparty.lean)), and with the per-pair FIFO channels of [Honda,
Yoshida and Carbone](https://doi.org/10.1145/2827695) the same holds asynchronously
([`AStep`](Async.lean), [`AConsistent.deadlock_free`](AsyncDeadlock.lean)). Projecting an atomic
choreography to session types ([`projProto_op`](Projection.lean)), a choreography of matched
send-receive blocks with local operations reaches completion
([`projFamily_linear_reaches`](ProjectionConsistency.lean),
[`projFamily_linearL_reaches`](LinearLocal.lean), with broadcast
[`projFamily_bcast_reaches`](Broadcast.lean)), is consistent
([`linearL_consistent`](BlockConsistency.lean)) and asynchronously consistent
([`linearL_aconsistent`](AsyncBlockConsistency.lean)). When the centralised output of an atomic
choreography is a given computation ([`OutputMatches`](OutputMatches.lean)), the scheduled execution
has distance 0 from it ([`atomicEPP_uc_zero`](AtomicDistanceZero.lean)). Graded refinement of local
protocols composes additively ([`sub_trans`](Graded.lean)).

The examples model the message flow of key exchanges (Noise IK, EDHOC, WireGuard, SSH, Kerberos,
CPace), oblivious transfer, MLS epochs and further protocols, and prove each realisable
synchronously and asynchronously ([`edhoc_session_reaches`](Examples/SecureChannels.lean),
[`noiseIK_async_reaches`](Examples/SecureChannelsAsync.lean),
[`mls_epoch_reaches`](Examples/MLS.lean),
[`simplestOT_session_reaches`](Examples/ObliviousTransfer.lean),
[`svr3_session_reaches`](Examples/MiscProtocols.lean)); projections match the shape of the RFC
transcript ([`noiseIK_realizes_transcript`](Examples/TranscriptKAT.lean),
[`right_protocol_communication_structure`](Examples/ProtocolValidation.lean),
[`sigma_prover_shape`](Examples/ProtocolValidationExtended.lean)) and the typestate machine exactly
([`tls13_client_identity`](Examples/TypestateProjectionIdentity.lean)), and the Rust printer of the
typestate machine denotes the session it prints ([`denote_emit`](Examples/RustAstEmit.lean)); the
smallest consistent session is [`Γ0_consistent`](Examples/SingleMessage.lean).
