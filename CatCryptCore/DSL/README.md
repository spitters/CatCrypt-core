# DSL: languages for protocols, games and constructions

A security proof in the library has three kinds of text: the protocol, the games of its proof, and
the construction, which states that the protocol realizes an ideal system under named assumptions.
Each has a language with a semantics in reactive systems, so that a statement in one language composes with the others
through [realization](../Crypto/UC.md).

```mermaid
flowchart LR
  F[flow description] -->|role programs| P[party programs]
  F -->|cell protocol| Q[Squirrel protocol]
  F -->|untrusted printers| T[SAPIC+, ProVerif]
  Q -->|one oracle per action| G[game language]
  P --> S[reactive systems]
  Q --> S
  G --> S
  S --> C[construction with a demand]
```

## Protocols

The [party language](../Crypto/Party/README.md) writes each party as a program in `do` notation that receives,
samples, sends and calls subroutines. It is the language of protocols, ideal functionalities and
simulators in universal composability, for classical and for quantum parties.

A [flow description](../Squirrel/README.md#flow-descriptions) states a protocol once, as roles whose
blocks receive a message, check it and answer, with symbolic terms, sessions as an index, tables and
phases. The programs of its role sessions, run beside a scheduler that holds the store, are trace
equivalent to its Squirrel protocol, when every block has exactly one success action and the message
data are countable ([party system of a flow](../Squirrel/FlowPartySystem.lean)). The same description
prints as a SAPIC+ theory or a ProVerif file.

## Games

The [game language](../GameLang/README.md) writes the games of a proof as packages of oracles and
checks a sequence of games in the kernel. [Squirrel](../Squirrel/README.md) protocols are proved
equivalent by the rules of the Squirrel prover, each a reduction with a bound. A Squirrel protocol
with cells is a package of the game language.

## Constructions

The command `construction` states that a protocol realizes an ideal system behind a simulator, under
a family of assumptions, with a demand: for each environment, the adversaries against the
assumptions and the statistical terms that the proof uses. The bound is the sum of their errors and
is computed from the demand ([`Construction`](../Crypto/UCConstruction.lean)). The `crypto` rule of Squirrel
is such a construction, with one adversary against its game equivalence
([the rule as a construction](../Squirrel/CryptoRule/RuleDemand.lean)):

```lean
construction crypto_rule_construction (E : GameEquiv N F) (P Q : SqProto N F A)
    (D : SimProto E.I A) {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) :
    P.sys realizes Q.sys under fun _ : Unit => E.assumption
    demands fun c => {Challenge.prim () (D.oprot.reduction c.2)} := proof
```

The clause `behind S` names the simulator, which is the identity when the clause is absent. The
command `#demands` prints the assumptions, the reductions and the statistical terms of a
construction. The surface syntax and the report follow [ac-dsl](https://github.com/ac-dsl) by
Romano Genovese.

Constructions are obtained in these ways.

- X3DH constructs authenticated key exchange, and its demand is one gap Diffie–Hellman reduction
  for each pair of parties the environment names
  ([X3DH as a construction](../Crypto/AKE/X3DHConstruction.lean)).
- The TLS 1.3 handshake constructs unilaterally authenticated key exchange, under unforgeability of
  the server signatures and gap Diffie–Hellman ([TLS as a construction](../Crypto/AKE/TLSConstruction.lean)).
- The secure channel from a KEM, a key schedule and an AEAD demands one reduction to each
  ([the channel as a construction](../Crypto/AKE/ChannelConstruction.lean)); X3DH followed by the double
  ratchet demands the gap Diffie–Hellman reductions of X3DH and, per key, one secure-messaging
  reduction and the probability that the key is read twice
  ([the Signal stack as a construction](../Crypto/Messaging/SignalStackConstruction.lean)).
- TLS 1.3 with the record layer adds, per key, one PRG reduction, two AEAD reductions and the
  probability that the key is read twice ([the TLS stack](../Crypto/AKE/TLSStackConstruction.lean)); PKINIT
  demands two forgers per party, two gap Diffie–Hellman reductions and one-time AEAD reductions per
  reply-key session ([PKINIT](../Crypto/PKINIT/Construction.lean)); CPace demands two strong SDH
  reductions, one gap Diffie–Hellman reduction and a statistical term
  ([CPace](../Crypto/PAKE/CPaceConstruction.lean)).
- Against quantum environments with memory, a construction has the same challenges, and `#demands`
  prints its demand ([quantum constructions](../Quantum/QConstruction.lean)): the one-time pad over
  an insecure quantum channel demands nothing, two systems identical until a flag demand the flag
  mass, and key extraction of BB84 demands the leftover-hash term. A classical construction of
  systems that do not touch the heap lifts to quantum environments whose challenges carry their
  test, with the classical demand unchanged at the behavioural environment of each tested quantum
  environment; the signature functionality lifted this way demands its EUF-CMA reduction. Without
  the test in the challenge the bound is the supremum over the tests.
- Two constructions compose: the simulators compose and the demands add
  ([`Construction.trans`](../Crypto/UCConstruction.lean)).
- A checked game sequence is a construction of its last game from its first, whose demand lists the
  reduction of each cryptographic step, the event bounds and the statistical terms. A step that
  carries an arbitrary bound appears as an entry of its own
  ([demand of a sequence](../GameLang/SeqDemand.lean)).
- A compiled system inherits the construction of its source, with the same simulator and demand
  (clause `compiled by … from …`). With a leakage that respects the public view as an extra output
  (clause `leaking … respecting … at …`), the demand is taken at the reduced environment
  ([compiled systems](../Crypto/UCConstructionCompiled.lean)).

A construction adds no logic: it is a realization behind a simulator, a square of closed systems,
and a sound quantitative Diller–Nahm morphism whose forward part is the simulator and whose backward
part is the demand ([constructions](../Crypto/UCConstruction.lean)).

## Robust compilation

Robust compilation bounds the gap between a target and a source component in every context
(Patrignani, Künnemann and Wahby, [arXiv:1910.08634](https://arxiv.org/abs/1910.08634)). It is the
soundness of a morphism of the same kind, and passes compose by adding their demands. A concrete UC
statement gives a robust-compilation statement with one environment for each context, chosen as the
best outcome of the context, and a robust-compilation statement gives back a concrete UC statement
([robust compilation](../Crypto/RCDialectica.lean)).

## Influences

The syntax is read off from the bicategorical structure of the library. Protocols are the 1-cells
and simulators the 2-cells of the [protocol bicategory](../Category/ProtBicat.lean), the coPara
construction of Capucci and Gavranović over the cocartesian Kleisli category; open systems and
simulators form [squares](../Crypto/UCSquare.lean) that compose vertically and horizontally with
their bounds added. A construction is a square whose horizontal edges are closed systems
(`Construction.square`), its composite `Construction.trans` is vertical pasting, and its demand is
the bound of the square, read as a Diller–Nahm multiset: a construction is a sound quantitative
morphism of the Dialectica category whose backward part lists the challenges
([constructions](../Crypto/UCConstruction.lean)).

Other influences:

- The keywords of `construction` and the report `#demands` follow
  [ac-dsl](https://github.com/ac-dsl) by Romano Genovese.
- The word construction is that of U. Maurer and R. Renner, *Abstract Cryptography* (ICS 2011), and
  of U. Maurer, *Constructive Cryptography* (TOSCA 2011). For single-shot systems their notion is
  equivalent to universal composability against the dummy adversary
  ([constructive cryptography and UC](../Crypto/Bridges/ConstructiveCryptoUC.lean)).
- The game language follows the oracle calculus of
  [CryptoVerif](https://bblanche.gitlabpages.inria.fr/CryptoVerif/) (B. Blanchet) and the packages of
  state-separating proofs as formalized in [SSProve](https://github.com/SSProve/ssprove).
- The Squirrel semantics and rules are those of the [Squirrel prover](https://squirrel-prover.github.io/)
  (D. Baelde, S. Delaune, C. Jacomme, A. Koutsos, S. Moreau).
- Flow descriptions print as SAPIC+ theories and
  [ProVerif](https://bblanche.gitlabpages.inria.fr/proverif/) files.
- Robust compilation follows M. Patrignani, R. Künnemann and R. S. Wahby
  ([arXiv:1910.08634](https://arxiv.org/abs/1910.08634)).
