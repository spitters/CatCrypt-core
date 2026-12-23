# Squirrel

A computational semantics of the logic of the Squirrel prover (Baelde, Delaune, Jacomme,
Koutsos, Moreau, IEEE S&P 2021; Baelde, Koutsos, Lallemand, LICS 2023) over CatCrypt's reactive
systems, with concrete bounds. A protocol has names, function symbols, terms and actions
([`SqProto`](Syntax.lean)), and denotes a system ([`SqProto.sys`](Semantics.lean)) that draws the
valuation of its names at the first activation. An environment schedules the action instances,
supplies their inputs after seeing the earlier outputs and outputs a bit; it replaces Squirrel's
attacker, distinguisher and trace model at once. Squirrel's equivalence `frame_P ~ frame_Q` is
[`Indist`](../Crypto/UCTransparent.lean)` P.sys Q.sys ε`: every environment distinguishes the two
systems with advantage at most `ε` at that environment. A local formula holds with an error
([`SqHoldsH`](Semantics.lean)). Each cryptographic rule is a reduction defined in its file, and
its running time is certified in the companion `*Timed.lean` module.

## Structural rules

The structural rules are proved in [Structural.lean](Structural.lean). Squirrel's `fa` puts the
outputs of two protocols into one name-free context, with the bound taken at the environment that
applies the context; `deduce` is the same step for outputs equal to such a context. A condition is
rewritten by a local fact that it agrees with, at the error of that fact, and induction is a
hybrid over the rounds of the environment whose bound is the sum of the steps. A name output by
one action is renamed at bound `0` (global freshness), and a name occurring neither in the
protocol nor in `t` differs from `t` at every executed instance, with error `q / |N.Val s|` for
`q` rounds (local freshness).

## Cryptographic rules

The `prf` rule replaces the hashes under a PRF key by fresh names, with bound the PRF advantage
of an explicit reduction, on one side or on both ([PRF.lean](PRF.lean)); it covers hashes of name
messages under keys used several times ([`PRFNames.lean`](PRFNames.lean)), hashes of pairs
([`PRFPairs.lean`](PRFPairs.lean)) and hashes of arbitrary messages under keys used once, the step
`prf; fresh` ([PRFOnce.lean](PRFOnce.lean)). The `ddh` rule replaces `g^(ab)` by a fresh group
element at the DDH advantage ([DDH.lean](DDH.lean)), and `cca1` replaces plaintexts under
IND-CCA1 encryption ([CCA.lean](CCA.lean)). The local rules bound the bad event of a formula:
`euf` for a MAC at the EUF-CMA advantage ([EUF.lean](EUF.lean), and as an equivalence step in
[EUFRealizes.lean](EUFRealizes.lean)), `euf` for signatures, whose verification is public
([EUFSig.lean](EUFSig.lean)), `collision` at collision resistance ([CR.lean](CR.lean)), and
INT-CTXT over protocols with cells ([IntCtxt.lean](IntCtxt.lean)).

The `crypto` rule is the bi-deduction theorem of Baelde, Koutsos and Sauvage (CCS 2024, Thm. 1)
with an exact bound: a simulator that computes `P` against the left side of a game equivalence
and `Q` against its right side gives `Indist P.sys Q.sys` with bound the advantage of the
reduction between the two sides ([CryptoRule/Rule.lean](CryptoRule/Rule.lean)). A game equivalence is
CryptoVerif's `equiv L <=(p)=> R` with the probability replaced by the advantage of an explicit
adversary ([`GameEquiv`](CryptoRule/Equiv.lean)). The rule is also a
[construction](../DSL/README.md#constructions) that names the equivalence as its assumption and
the reduction as its demand, with a time and query certificate
([CryptoRule/RuleDemand.lean](CryptoRule/RuleDemand.lean)). The directory
[`CryptoRule/Games`](CryptoRule/Games) has the equivalences for PRF, the one-time pad, key
privacy, IND-CPA and IND-CCA KEMs, IND-CCA2, AEAD and oracle Diffie-Hellman. Against quantum
environments with a classical interface the same rule bounds the gap by the quantum advantage
between the two sides ([Quantum.lean](Quantum.lean)), following the safe quantum
interface of Baelde, Dallon, Delaune, Jacomme and Koutsos (CCS 2026, Sec. 5.4).

## Protocols with cells

[`State/`](State) extends protocols with mutable cells and states each rule over them: freshness
([`State/Fresh.lean`](State/Fresh.lean)), `prf`, `euf`, signatures, collision, AEAD and the
`crypto` rule ([State/CryptoS.lean](State/CryptoS.lean)). A hash read as a random oracle is a
lazily sampled table cell, CryptoVerif's random-oracle macro ([`State/RO.lean`](State/RO.lean)),
and the gap Diffie-Hellman rule holds at that oracle ([State/GdhRO.lean](State/GdhRO.lean)). A
formula of phase 0 holds with the bound it has in the cut of the protocol at the instances of
phase 1 ([State/Phase.lean](State/Phase.lean)). The reachable histories ([`SqProtoS.Reach`](State/Reach.lean))
give Squirrel's `depends`, `executable` and `const`: the dependency order and the executed
prefixes ([`State/HistOrder.lean`](State/HistOrder.lean)), and the last writer of a cell and its
constancy between two points ([`State/HistStore.lean`](State/HistStore.lean)).

## Flow descriptions

A flow description ([`FlowDesc`](Flow.lean)) states a protocol once, as roles whose blocks
receive an input, check equalities or search a list (Squirrel's `try find`), log at most one
event and output one term. Its readings as Squirrel protocols are these.

- [`FlowDesc.toSq`](Flow.lean) has one action per block and one per failure output, in program
  order; a correspondence ([`Corr`](Flow.lean)) is a local formula over its histories.
- [`FlowDesc.toSqS`](FlowState.lean) stores the inputs of each session in cells local to the
  session, as in the pure-cell discipline of SAPIC+, so that a block reads the inputs of the
  earlier blocks; at the store of a history its conditions and outputs are those of the blocks
  ([`FlowDesc.toSqS_condVal`](FlowState.lean)), and it realizes `toSq` at distance `0` when no
  block reads an earlier input, which is also proved in [FlowState.lean](FlowState.lean).
- [`FlowDescT.toSqST`](FlowTable.lean) adds the tables of ProVerif and SAPIC+, one cell per
  table; a `get` succeeds exactly when an executed `insert` wrote its key, and records the value
  of the newest such entry ([`FlowDescT.toSqST_get`](FlowTable.lean)).
- [`FlowDescP.toSqSP`](FlowPhase.lean) adds ProVerif's phases with one global phase cell; a block
  executes only in its phase ([`FlowDescP.exec_phase`](FlowPhase.lean)).
- [`FlowDesc.partySys`](FlowParty.lean) runs each role session as a party program beside a
  scheduler; that system and the protocol's realize each other at distance `0`, as proved in
  [FlowParty.lean](FlowParty.lean). For descriptions with tables, recorded terms and phases the
  programs share a store ([programs](FlowPartyState.lean)), and their system is trace equivalent to
  the cell protocol when every block has exactly one success action
  ([party system](FlowPartySystem.lean)).

The function symbols of a description can be the functions of a hax extraction, parametric in
the crate's dependency class and interpreted at an instance ([`DepsFam.funSig`](FlowDeps.lean)).
The package catcrypt-dy-bridge gives flow descriptions a reading as DyLean protocols.

[`FlowDesc.toSapic`](FlowSapic.lean) prints a description as a SAPIC+ theory (Cheval, Jacomme,
Kremer, Künnemann, USENIX Security 2022), the process language of Tamarin with exports to
ProVerif and DeepSec, and [`FlowDesc.toPv`](FlowPv.lean) and
[`FlowDescP.toPvP`](FlowPhase.lean) print ProVerif files, with `choice` for a biprocess. These
printers are untrusted: no theorem relates the printed text to the description.

## Game language and UC

A protocol with cells is a package of the game language with one oracle per action instance
([`SqProtoS.toPkg`](GameLang/Proto.lean)), whose calls are the steps of the protocol.

An equivalence of Squirrel protocols, followed by a view equality with a simulator running with
a functionality, gives realization of the functionality behind the simulator and concrete UC
emulation, for protocols without cells ([UC/Bridge.lean](UC/Bridge.lean)) and with cells
([UC/BridgeS.lean](UC/BridgeS.lean)). The Diffie-Hellman exchange realizes the ideal key exchange
([UC/DHExchange.lean](UC/DHExchange.lean)), and the signed Diffie-Hellman exchange of Canetti and
Krawczyk (EUROCRYPT 2002) realizes the ideal authenticated key exchange
([UC/SignedDH.lean](UC/SignedDH.lean)), each with the simulator's running time certified.

## Tactics

[`Tactic/Steps.lean`](Tactic/Steps.lean) and [`Tactic/StateSteps.lean`](Tactic/StateSteps.lean)
have one tactic for each proof step of the Squirrel prover over its rule theorem, so that a
Squirrel proof transcribes step for step. A tactic takes the data of the step and its hypotheses;
the engine ([`Tactic/Engine.lean`](Tactic/Engine.lean)) unifies the rest with the goal and leaves
the side conditions it does not close as goals. The tactic `sq_crypto`
([`Tactic/SqCrypto.lean`](Tactic/SqCrypto.lean)) applies the `crypto` rule at a registered
equivalence, translates the bi-protocol into a simulator and closes the deduction goals by a
decision procedure ([`SimProto.deduces_of_check`](Tactic/Deduce.lean)). The tactic `sq_hist`
([`Tactic/SqHist.lean`](Tactic/SqHist.lean)) closes the goals of `depends`, `executable` and
`const`.

## Examples

The examples prove the following properties. Unlinkability of
BasicHash ([Examples/BasicHash.lean](Examples/BasicHash.lean)), of Hash Lock
([Examples/HashLockUnlink.lean](Examples/HashLockUnlink.lean)) and of the Molnar–Wagner tags
([Examples/MW.lean](Examples/MW.lean)); anonymity of Private Authentication
([Examples/PrivateAuth.lean](Examples/PrivateAuth.lean)); real-or-random keys of the KEM-based key
exchange of Boyd, Cliff, González Nieto and Paterson ([Examples/KEMKE.lean](Examples/KEMKE.lean)),
also against quantum environments ([Examples/KEMKEQuantum.lean](Examples/KEMKEQuantum.lean));
robustness of the XOR and XOR-then-MAC KEM combiners
([Examples/KEMCombXor.lean](Examples/KEMCombXor.lean),
[Examples/KEMCombXorMacCCA.lean](Examples/KEMCombXorMacCCA.lean)); absence of replay for YubiKey
with counter cells ([Examples/YubiKey.lean](Examples/YubiKey.lean)); authentication and secrecy of
an X3DH-shaped exchange ([Examples/X3DHAuth.lean](Examples/X3DHAuth.lean),
[Examples/X3DHSecrecy.lean](Examples/X3DHSecrecy.lean)) and of the Noise IK key schedule
([Examples/NoiseIKAuth.lean](Examples/NoiseIKAuth.lean),
[Examples/NoiseIKSecrecy.lean](Examples/NoiseIKSecrecy.lean)); forward secrecy of a
Diffie-Hellman exchange with a leaked long-term key
([Examples/FSKeyExchange.lean](Examples/FSKeyExchange.lean)).

Signal's X3DH with a bounded double ratchet is a flow with a table and phases
([`Examples/SignalFlow.lean`](Examples/SignalFlow.lean)). Its four correspondences hold at the
random oracle with a bound of reduction advantages and statistical terms
([Examples/SignalAuthMain.lean](Examples/SignalAuthMain.lean)), and the user-level
correspondence of Sesame over Signal (Blanchet, Fromherz, Jacomme, Lipp, Mera, "CV2F*", section
5) holds with the libsignal fix that puts the user identifiers into the associated data
([Examples/SignalSesameUser.lean](Examples/SignalSesameUser.lean)). Bertie's TLS 1.3 handshake is a flow with
a server database and a compromise phase ([`Examples/BertieFlow.lean`](Examples/BertieFlow.lean)).
