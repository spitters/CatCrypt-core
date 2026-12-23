# CatCrypt

CatCrypt is a Lean 4 library with one treatment of cryptography in the computational model and of
quantum computation. The two are connected by category theory, by program logics, by compilers and
by composable security. Security theorems bound the advantage of every adversary by advantages of
explicit reductions, each with a time certificate. Modules are under the root `CatCryptCore`,
declarations in namespaces under `CatCrypt`.

[VCV-io](https://github.com/Verified-zkEVM/VCV-io) is a sibling library for verified cryptography in
Lean. The foundations the two share, quantum information and the quantum random-oracle model, are
developed in [lean-crypto-foundations](https://github.com/lean-crypto-foundations).

Documentation: [API reference](https://spitters.github.io/CatCrypt-core/),
[blueprint](https://spitters.github.io/CatCrypt-core/blueprint/) with its
[dependency graph](https://spitters.github.io/CatCrypt-core/blueprint/dep_graph_document.html),
[The Joy of Cryptography in CatCrypt](JoyOfCrypto.md), the [index of proof methods by goal](METHODS.md),
and [design and influences](DESIGN.md).

## Main results

- **Compiler correctness and constant time.** For a program the [CatCrypt compiler](https://github.com/spitters/catcrypt-compiler)
  accepts, the emitted bytes compute the value of the source on a model of x86-64
  ([`haxc_correct_auto`](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Crypto/SecureCompilation/Haxc/RegionLinkCall.lean)), and two
  runs that agree on public inputs have equal leakage traces
  ([`haxc_ct_proved_all`](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Crypto/SecureCompilation/Haxc/ComposeCTStraight.lean)); the
  two together are robust compilation
  ([`haxc_rc_proved_all`](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Crypto/SecureCompilation/Haxc/RCInstance.lean)).
- **A verified quantum compiler.** Every optimisation level of the quantum compiler preserves the
  channel of a circuit ([`fullOptimize_unitaryCorrect`](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Quantum/Optimization/UnitarySoundCapstone.lean)),
  with sound ZX extraction, compilation of quantum programs to dynamic circuits and checked routing
  ([quantum compiler](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Quantum/README.md)).
- **Extracted implementations.** The Signal protocol, from X3DH and PQXDH to the double and triple
  ratchet, realizes a secure-messaging functionality, and its Rust implementations, extracted by
  hax, are related to the models; the handshake and record layer of the Bertie implementation of
  TLS 1.3, extracted by hax, have an end-to-end bound at explicit reductions
  ([Signal](CatCryptCore/Crypto/Signal/README.md), [TLS 1.3](CatCryptCore/Crypto/TLS/README.md)).
- **Post-quantum security.** ML-KEM-512 of FIPS 203 is IND-CCA secure against quantum adversaries
  in the quantum random-oracle model, with a numeric bound ([ML-KEM](CatCryptCore/Crypto/MLKEM/README.md)).
- **A composable quantum protocol.** The quantum one-time pad over an insecure quantum channel
  realizes the confidential channel at distance zero behind a simulator that prepares EPR pairs
  ([`qotpInsecure_realizesSimQ`](CatCryptCore/Quantum/QOTPInsecure.lean)).

## Categories

Programs are morphisms of the Kleisli category of a stateful probabilistic monad; state-separated
packages, reactive systems and open systems compose in it, and realization is preserved along
pullbacks of environments ([foundations](CatCryptCore/Core/README.md), [UC and composition](CatCryptCore/Crypto/UC.md)).
Costed programs are morphisms of the Diller–Nahm category, in which time certificates compose by use
counts ([containers](CatCryptCore/Container/README.md), [complexity](CatCryptCore/Complexity/README.md)).
Quantum programs are instruments and completely positive maps, and the lift of classical systems that do
not touch the heap to quantum ones is a functor that preserves and reflects realization ([quantum](CatCryptCore/Quantum/README.md)).

## Program logics

- Probabilistic relational Hoare logic over the program monad, with sampling from arbitrary
  distributions and unbounded loops ([foundations](CatCryptCore/Core/README.md)).
- A graded weakest-precondition kernel in the style of `Std.Do`, with a separating product, a frame
  rule, relational triples and transfer along monad morphisms ([graded weakest preconditions](CatCryptCore/XDijkstra/README.md)).
- Refinement between programs of different languages by weakest preconditions
  ([refinement](CatCryptCore/Refinement/README.md)).
- Separation logic over the heap propositions of Iris-Lean, for probabilistic and for quantum
  programs, with error credits that pay for discarded probability mass
  ([separation logic](CatCryptCore/Crypto/Bridges/README.md)).
- Quantum Hoare and relational logics ([quantum](CatCryptCore/Quantum/README.md)), and the tactic
  `catcrypt_auto`, which closes a leaf goal by the tactics registered for its shape
  ([proof automation](CatCryptCore/Tactics/README.md)).

## Composable security

- Games, advantage, hybrid arguments, the fundamental lemma of game playing, forking lemmas and the
  standard assumptions ([game-based proofs](CatCryptCore/Crypto/README.md)).
- Universal composability with explicit simulators, parallel and sequential composition, adversary
  absorption and changes of semantics ([UC and composition](CatCryptCore/Crypto/UC.md)).
- Time certificates: every reduction and simulator has a costed form, an erasure theorem and a time
  theorem, derived by a cost translation proved sound against a deep call-by-value language
  ([complexity](CatCryptCore/Complexity/README.md)).
- Quantum universal composability and the quantum random-oracle model, with one-way to hiding,
  measure-and-reprogram and the compressed oracle ([quantum](CatCryptCore/Quantum/README.md)).

## Compilers and extraction

Rust code enters through hax, whose Lean library and backend are
[hax-lean](https://github.com/spitters/hax-lean), and through [Aeneas](https://github.com/AeneasVerif/aeneas),
whose Lean output the compiler reads as a front ([`reifyAeneas%`](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Crypto/SecureCompilation/AeneasFront/Reify.lean)).
A compiled system inherits the security statement of its source, with the same simulator and bound
([compiled systems](CatCryptCore/Crypto/UCConstructionCompiled.lean)).

## Protocols and schemes

- [Signal](CatCryptCore/Crypto/Signal/README.md): X3DH, PQXDH, the double and triple ratchet and their composition.
- [TLS 1.3](CatCryptCore/Crypto/TLS/README.md) and [key schedules](CatCryptCore/Crypto/KeySchedule/README.md),
  with the key schedule of TLS 1.3 as a key-derivation graph.
- [ML-KEM](CatCryptCore/Crypto/MLKEM/README.md): the FIPS 203 specification and its security in the QROM.
- [Σ-protocols](CatCryptCore/Crypto/SigmaProtocol/README.md) and
  [Fiat–Shamir in the random-oracle model](CatCryptCore/Crypto/FiatShamirROM/README.md).
- [Consensus](CatCryptCore/Consensus/README.md): accountable safety of the Casper FFG finality gadget.

## Influences

The categorical treatment of the program logic of cryptographic proofs, with state-separated
packages over a probabilistic relational logic and a monadic semantics, is that of
[SSProve](https://eprint.iacr.org/2021/397) (C. Abate, P. G. Haselwarter, E. Rivas, A. Van Muylder,
T. Winterhalter, C. Hriţcu, K. Maillard, B. Spitters, TOPLAS 2023). The compiler theorems and the
proofs over extracted implementations close the gap between implementations and security proofs
that *The Last Mile* (J. B. Almeida et al., IEEE S&P 2020, [arXiv:1904.04606](https://arxiv.org/abs/1904.04606))
and *The Last Yard* (P. G. Haselwarter, B. S. Hvass, L. L. Hansen, T. Winterhalter, C. Hriţcu,
B. Spitters, CPP 2024, [ePrint 2023/185](https://eprint.iacr.org/2023/185)) identify.

## DSL

Languages for protocols, games and constructions: flow descriptions, the game language, the
Squirrel logic and the `construction` command, which states that a protocol realizes an ideal system
under named assumptions ([DSL](CatCryptCore/DSL/README.md)).

## Citing

> B. Spitters. *CatCrypt: From Rust to Cryptographic Security in Lean.* Cryptology ePrint
> Archive, Paper 2026/604, <https://eprint.iacr.org/2026/604>. Work in progress.
