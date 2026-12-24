# Concurrent choreographies

A mechanization of the choreographies over real and idealized hosts of [Acay, Gancher, Recto and
Myers](https://doi.org/10.1109/CSF61375.2024.00021), with information-flow labels, an adversarial
network and malicious parties, and of open choreographies with symbolic terms and sessions. The
[choreography library](../README.md) describes the language they extend.

Labels are pairs of positive principal formulas with a decided trust order
([`canFlow_of_le`](Label.lean)). The source language over an abstract local language has an honest
run ([`Stmt.runHonest_eq_eval`](Source.lean)); its type system enforces the nonmalleable information
flow of [Cecchetti, Myers and Arden](https://doi.org/10.1145/3133956.3134054), with
termination-insensitive noninterference for programs without downgrades
([`ni_no_declassify`](Typing.lean)). Choreographies over real and idealized hosts
([`CStmt`](Choreo.lean)) share the input events and outputs of the ideal functionality
([`IEvent`](Ideal.lean)), induce an attack on the parties from one on the hosts
([`Attack.toParties`](Parties.lean)), run centrally under corruption, and without corruption emit
the outputs of the honest run ([`choreoSys_noCorruption_eq_runHonest`](ChoreoSys.lean)). The
synchronization judgment ([`Synced`](Sync.lean)) is met by the output of the minimal synchronization
pass ([`syncMin_synced`](Sync.lean)), which is computed on tables of the context
([`syncMin_eq_syncMinFast`](SyncFast.lean)).

The asynchronous semantics ([`choreoConcSysWith`](ChoreoConc.lean)) keeps messages in channel queues
until the adversary delivers them and lets malicious senders inject messages; steps of distinct
parties commute ([`CConf.conc_step_diamond`](ChoreoConc.lean)). The ideal semantics, concurrent and
sequential ([`concIdealSys`](ChoreoIdeal.lean), [`seqIdealSys`](ChoreoIdeal.lean)), and the real
semantics with one-step communication ([`choreoRealSysWith`](ChoreoReal.lean)) share one syntax. The
sequentialization theorem (Thm VI.2 of Acay et al.) holds behind a simulator that keeps a copy of
the concurrent configuration, honest inputs included
([`conc_ideal_realizes_seq`](ChoreoIdealSync.lean)). The asynchronous link (§VII) holds for
choreographies meeting the static conditions [`CStmt.Src`](ChoreoRealInv.lean) and
[`CStmt.PubOK`](ChoreoRealInv.lean), through a per-party invariant preserved by every event
([`ConcInv.pres`](ChoreoRealInvMal.lean)), behind the simulator [`asyncSim`](ChoreoReal2.lean),
which keeps a copy of the asynchronous state and forwards the steps that change its erasure. For a
capability whose powers the label permits under the attack ([`capReq`](Cap.lean)), the one-message
channel realizes the label-aware ideal channel at distance 0
([`chanSys_realizes_labChan_of`](Cap.lean)). The simulators carry time certificates: the channel
simulator `chanSim` [per step](CapTimed.lean), the sequentialization simulator with a graded bound
([`seqSim.timeBoundGraded_timed`](ChoreoIdealTimed.lean)), and the simulator of the asynchronous
link [per step](ChoreoReal2Timed.lean), linearly in the answer on resumption
([`asyncSim.resume_stepTime_le`](ChoreoReal2Costs.lean)) and with a potential bound, polynomial time
relative to import ([`asyncSim.importLinear`](ChoreoReal2Pot.lean)); the cost companions of ideal
statements are shared ([`IStmt.costWeight_stepWithL`](ChoreoIdealCosts.lean)).

Schedules of a stateful handler related by swaps of independent events give the same run
([`exec_eq_of_lswapEq`](../SchedKeller.lean) for exchanges of enabled events), as in the trace
theory of [Mazurkiewicz](https://doi.org/10.1007/3-540-17906-2_30)
([`exec_eq_of_proj`](../SchedSwap.lean)), and in a persistent commutative control system any two
schedules ending at a terminal state do, after [Keller](https://doi.org/10.1145/360248.360251)
([`exec_eq_of_terminal`](../SchedKellerTerminal.lean)).

## Open choreographies

In an open choreography ([`OChor`](OpenChoreo.lean)) a communication is an output to the adversary
and an input from it, terms are symbolic and sessions are indexed. Its projection to a flow
description with tables prints as a SAPIC+ theory or a ProVerif file, and the system of projected
role sessions is trace equivalent to the protocol of the flow description
([`OChor.sys_traceEq`](OpenChoreo.lean)). On a connected choreography the forwarding adversary
executes a session exactly when its centralised run does not fail
([`OChor.honest_run`](OpenChoreo.lean)); without a nonce check, one message is accepted by two
sessions of the receiver ([`Replay.replay_reorder`](OpenChoreo.lean)).
