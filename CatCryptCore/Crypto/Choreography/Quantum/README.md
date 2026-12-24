# Quantum choreographies

Quantum choreographies of the [choreography library](../README.md).

A quantum choreography is a global program over parties sharing a register of named qubits, after
[Qoreo](https://doi.org/10.48550/arXiv.2607.20391) and the quantum multiparty session types of
[Lanese, Dal Lago and Choudhury](https://doi.org/10.1007/978-3-031-77382-2_22): a party applies a
subinstrument to qubits it owns, and qubit communication moves ownership. The register is an
instrument signature ([`qSig`](QSig.lean)). Well-ownership is decided
([`checkOwn_iff`](QChoreo.lean)); operations placed on disjoint qubits commute
([`placeOn_comm`](PlaceOnComm.lean)). The projected parties are step-equivalent to the centralised
semantics ([`projNet_stepEq`](QProject.lean)) and emulate it at distance 0
([`projNet_emulatesΩ`](QProject.lean)); ownership holds on every reachable state of the concurrent
form ([`qNextFoot_disj_wo`](../InstrChoreoConcSchedQuantum.lean),
[`handoverEx_emulatesΩ`](../InstrChoreoConcQuantum.lean)). The centralised run of teleportation is
the identity channel from Alice's input qubit to Bob's ([`teleport_correct`](TeleportCorrect.lean)),
and teleportation emulates its centralised semantics at distance 0
([`teleport_emulatesΩ`](Teleport.lean)), as do the BB84 round and the quantum one-time pad
([`qotp_emulatesΩ`](QOTPChoreo.lean)); in a BB84 round every outcome with agreeing bases and
differing bits has the zero branch ([`bb84_sifted_agree`](BB84Choreo.lean), with
[`prepK_complete`](../../../Quantum/BB84Prep.lean)); the projected quantum one-time pad over an
insecure channel realizes the confidential quantum channel with Pauli tampering behind the EPR
simulator at distance 0 ([`qotpNet_realizesSimQ`](QOTPTransfer.lean)), in the quantum UC model of
[Unruh](https://doi.org/10.1007/978-3-642-13190-5_25).
