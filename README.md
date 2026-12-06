# CatCrypt Core

CatCrypt Core is a Lean 4 library of foundations and concrete security proofs for cryptography.
Its security theorems bound the advantage of every adversary by advantages of explicit
reductions, each with a time certificate, and they range from game-based proofs of primitives to
universally composable protocols, extracted Rust implementations and quantum adversaries. Modules
are under the root `CatCryptCore`, declarations in namespaces under `CatCrypt`.

Documentation: [API reference](https://spitters.github.io/CatCrypt-core/),
[blueprint](https://spitters.github.io/CatCrypt-core/blueprint/) with its
[dependency graph](https://spitters.github.io/CatCrypt-core/blueprint/dep_graph_document.html),
[The Joy of Cryptography in CatCrypt](JoyOfCrypto.md), which maps the chapters of Rosulek's
textbook to the worked schemes in `CatCryptCore/Examples/`, and [design and influences](DESIGN.md).

## Foundations and program logics

- [Foundations](CatCryptCore/Core/README.md): sub-distributions, the stateful probabilistic
  program monad, probabilistic relational Hoare logic, sampling from arbitrary distributions and
  unbounded loops, state-separated packages, the Kleisli category of the monad, and a deep
  embedding of programs with its bridge to the shallow one.
- [Graded weakest preconditions](CatCryptCore/XDijkstra/README.md): a kernel in the style of
  `Std.Do` that adds a grade, a separating product with a frame rule, relational triples and
  transfer along monad morphisms.
- [Refinement](CatCryptCore/Refinement/README.md): refinement between programs of different
  languages by weakest preconditions; a quantum channel refines another along the identity exactly
  when the two are equal, and refinement up to an error composes additively.
- [Separation logic](CatCryptCore/Crypto/Bridges/README.md): a monad with a weakest precondition
  on total states has a separation logic over the heap propositions of Iris-Lean with a frame
  rule for every program; for the program monad it gives a separating refinement.
- [Proof automation](CatCryptCore/Tactics/README.md): `catcrypt_auto` closes a leaf goal by the
  tactics registered for its shape, and libraries register shapes for their own goals.

## Security proofs, cost and composition

- [Game-based proofs](CatCryptCore/Crypto/README.md): games and advantage, hybrid arguments, the
  fundamental lemma of game playing, forking lemmas, knowledge soundness of KZG in the algebraic
  group model, the assumptions, the Fujisaki–Okamoto transforms and Montgomery curves.
- [Time certificates and complexity](CatCryptCore/Complexity/README.md): every reduction and
  simulator has a costed form, an erasure theorem and a time theorem, derived by a cost
  translation proved sound against a deep call-by-value language; certificates compose by use
  counts in the Diller–Nahm category, and realization is indexed by time budgets.
- [UC and composition](CatCryptCore/Crypto/UC.md): realization is preserved along environment
  pullbacks, of which open systems, hybrids, parallel composition, the cascade, adversary
  absorption and changes of semantics are instances, with time certificates of the reduced
  environments and a quantum analogue.
- [Party language](CatCryptCore/Crypto/Party/README.md): classical and quantum parties written as
  programs in `do` notation and denoted as reactive systems, with wiring diagrams, a relational
  program logic and derived time certificates.
- [Containers](CatCryptCore/Container/README.md): costed programs as morphisms of the
  Diller–Nahm category, a logic whose derivations are programs with bounded demand, extractors and
  rewinding as realizers, bound extraction from classical proofs, and relational parametricity of
  containers.
- [Quantum](CatCryptCore/Quantum/README.md): instruments and completely positive maps, the diamond
  norm, quantum reactive systems and quantum UC, quantum Hoare and relational logics, and the
  quantum random-oracle model with one-way to hiding, measure-and-reprogram and the compressed
  oracle.

## Protocols and schemes

- [Signal](CatCryptCore/Crypto/Signal/README.md): X3DH and PQXDH realize key-exchange
  functionalities, the double and triple ratchet have concrete corruption and authenticity bounds,
  and their composition realizes a secure-messaging functionality; the Rust implementations are
  extracted by hax and related to the models.
- [Key schedules](CatCryptCore/Crypto/KeySchedule/README.md): key schedules as key-derivation
  graphs, from which the game, the hop chain and the simulator are generated, with the bounds of
  the TLS 1.3 key schedule.
- [TLS 1.3](CatCryptCore/Crypto/TLS/README.md): an end-to-end bound for the extracted handshake and
  record layer of the Bertie implementation, at explicit reductions.
- [ML-KEM](CatCryptCore/Crypto/MLKEM/README.md): the FIPS 203 specification and IND-CCA security
  of ML-KEM-512 against quantum adversaries in the quantum random-oracle model.
- [Σ-protocols](CatCryptCore/Crypto/SigmaProtocol/README.md) and
  [Fiat–Shamir in the random-oracle model](CatCryptCore/Crypto/FiatShamirROM/README.md):
  Σ-protocols for linear relations, the Fiat–Shamir transform with concrete bounds, and the
  relation to the CFRG drafts and their extracted implementation.
- [Consensus](CatCryptCore/Consensus/README.md): accountable safety of the Casper FFG finality
  gadget over Nakamoto-style proof of stake, with chain growth, chain quality and common prefix.
- [GameLang](CatCryptCore/GameLang/README.md): a first-order game language for the oracle calculus
  of CryptoVerif, packages with imports and Squirrel protocols, whose passes are proved sound; it
  also holds the semantic model of CryptoVerif games.

## Citing

> B. Spitters. *CatCrypt: From Rust to Cryptographic Security in Lean.* Cryptology ePrint
> Archive, Paper 2026/604, <https://eprint.iacr.org/2026/604>. Work in progress.
