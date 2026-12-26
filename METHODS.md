# Methods by goal

Each entry names what one wants to prove and the declaration to start from. The file is generated
from `METHODS.tsv` by `scripts/methods.py gen`; `scripts/methods.py find <words>` searches the goals
and their synonyms.

## Game proofs

- **Two games differ only after an event; bound the advantage by its probability**: [`advantage_upto_bad`](CatCryptCore/Crypto/BadEvent.lean), [document](CatCryptCore/Crypto/README.md).
  Also: identical until bad, failure event, fundamental lemma of game playing.
- **A chain of n games; bound the end-to-end advantage by the sum of the steps**: [`advantage_hybrid_dep`](CatCryptCore/Crypto/HybridArgument.lean), [document](CatCryptCore/Crypto/README.md).
  Also: hybrid argument, n-step, triangle inequality, telescoping.
- **A distance or advantage goal to be split into named hops**: [`hop_chain`](CatCryptCore/Tactics/AutoArms.lean), [document](CatCryptCore/Tactics/AGENTS.md).
  Also: game hop, triangle, transitivity.
- **A leaf goal of a game proof whose closing rule is unknown**: [`catcrypt_auto`](CatCryptCore/Tactics/AutoDispatchCore.lean), [document](CatCryptCore/Tactics/README.md).
  Also: automation, close a goal, suggest a proof.
- **Two programs related step by step under an invariant**: [`ssprove_sync`](CatCryptCore/Tactics/Sync.lean), [document](CatCryptCore/Tactics/AGENTS.md).
  Also: pRHL, relational Hoare logic, coupling, equivalence of programs.
- **Equality of two composed packages**: [`pkg_coherence`](CatCryptCore/Tactics/PkgCoherence.lean), [document](CatCryptCore/Tactics/AGENTS.md).
  Also: link, parallel composition, interchange, state separation.
- **A game with an adaptive adversary that asks oracle queries**: [`OracleAdv`](CatCryptCore/Crypto/OracleAdversary.lean), [document](CatCryptCore/Crypto/ConcreteSecurity.md).
  Also: oracle access, adaptive queries, interactive adversary, reduction.
- **A property of every outcome of an oracle run**: [`RunSP`](CatCryptCore/Crypto/OracleAdvWP.lean).
  Also: invariant of a run, support, postcondition, reachable states.
- **Show that a reduction asks at most q queries**: [`query_bound`](CatCryptCore/Tactics/QueryFold.lean), [document](CatCryptCore/Tactics/AGENTS.md).
  Also: number of queries, query budget, query complexity.
- **Run a reduction through a protocol that uses a keyed primitive**: [`KeyedGame`](CatCryptCore/Crypto/UCOracleGame.lean), [document](CatCryptCore/GameLang/README.md).
  Also: linking, plug an adversary into a protocol, keyed oracle.
- **Replace a random function drawn in advance by one sampled on demand**: [`realGame_apply_eq_rfGame`](CatCryptCore/Crypto/EagerLazyRF.lean), [document](CatCryptCore/Crypto/README.md).
  Also: eager and lazy sampling, random oracle table, lazy random function.
- **Replace a random permutation by a random function**: [`PRPPRFSwitching`](CatCryptCore/Crypto/PRPPRFSwitching.lean), [document](CatCryptCore/Crypto/README.md).
  Also: switching lemma, block cipher, birthday bound.
- **Extract a witness from two accepting runs with different challenges**: [`qFork_success_ge_existential`](CatCryptCore/Crypto/GeneralForkingLemma.lean), [document](CatCryptCore/Crypto/README.md).
  Also: rewinding extractor, special soundness, general forking lemma.
- **Draw the values of an oracle in normal form in advance on a tape**: [`run_nf_eq_tape`](CatCryptCore/Crypto/Messaging/CKATape.lean) (experimental).
  Also: eager sampling, tape of coins, normal-form oracle, uniform tape, query bound.

## Generic transforms

- **Unforgeability of a signature obtained from a sigma protocol**: [`fiatShamir_rom_eufcma`](CatCryptCore/Crypto/FiatShamirROM/Reduction.lean), [document](CatCryptCore/Crypto/FiatShamirROM/README.md), [example](CatCryptCore/Crypto/Schnorr/ROMReduction.lean).
  Also: Fiat-Shamir, random oracle, EUF-CMA, identification scheme, HVZK.
- **Unforgeability of a signature from MPC in the head**: [`eufcma_le`](CatCryptCore/Crypto/FiatShamirROM/MPCitH.lean), [document](CatCryptCore/Crypto/FiatShamirROM/README.md).
  Also: MPCitH, ZKBoo, KKW, zero-knowledge proof of a circuit, one-way function.
- **Unforgeability of a salted hash-and-sign signature against quantum adversaries**: [`SaltedHashSign`](CatCryptCore/Quantum/QROM/SaltedHashSign.lean), [document](CatCryptCore/Quantum/README.md).
  Also: GPV, preimage sampleable function, UOV, Falcon, trapdoor, QROM.
- **IND-CCA security of a KEM from an IND-CPA encryption scheme**: [`foNotBot_indcca_of_indcpa`](CatCryptCore/Crypto/KEM/FOTransform.lean), [document](CatCryptCore/Crypto/README.md), [example](CatCryptCore/Crypto/KEM/FOTransformWitness.lean).
  Also: FO transform, chosen ciphertext, decapsulation oracle, implicit rejection.

## Protocol languages

- **A long game sequence that a checker should verify**: [`sound`](CatCryptCore/GameLang/Seq.lean), [document](CatCryptCore/GameLang/README.md), [example](CatCryptCore/GameLang/NoiseIKKeySecrecy.lean).
  Also: CryptoVerif, sequence of games, verified passes, deep embedding of games.
- **One exact hop of a game sequence**: [`gamelang_hop`](CatCryptCore/Tactics/AutoGameLang.lean), [document](CatCryptCore/GameLang/AGENTS.md) (experimental).
  Also: single pass, exact step.
- **Give meaning to a game written in the style of CryptoVerif, or import a CryptoVerif proof**: [`Game`](CatCryptCore/CryptoVerif/Game.lean), [document](CatCryptCore/CryptoVerif/README.md).
  Also: CV, oracle calculus, trace import, cv2lean.
- **Apply a cryptographic assumption to a goal about messages of a protocol**: [`sq_crypto`](CatCryptCore/Squirrel/Tactic/SqCrypto.lean), [document](CatCryptCore/Squirrel/README.md).
  Also: bi-deduction, indistinguishability of terms, Squirrel prover.
- **Which actions of a trace happened before, are executable or fix a value**: [`sq_hist`](CatCryptCore/Squirrel/Tactic/SqHist.lean), [document](CatCryptCore/Squirrel/README.md).
  Also: dependency, happens before, trace.
- **One description of a protocol that several tools and semantics read**: [`FlowDesc`](CatCryptCore/Squirrel/Flow.lean), [document](CatCryptCore/Squirrel/README.md).
  Also: message flow, protocol description, roles, Alice and Bob.
- **Read a protocol flow as communicating parties, with state and phases**: [`FlowPartySystem`](CatCryptCore/Squirrel/FlowPartySystem.lean), [document](CatCryptCore/Squirrel/README.md) (experimental).
  Also: stateful flow, tables, party system, reactive.
- **Export a protocol to ProVerif or SAPIC+**: [`toPv`](CatCryptCore/Squirrel/FlowPv.lean), [document](CatCryptCore/Squirrel/README.md).
  Also: symbolic model, Tamarin, applied pi calculus, print a model.
- **Write the parties of a protocol as programs with messages**: [`ProgE`](CatCryptCore/Crypto/Party/ProgE.lean), [document](CatCryptCore/Crypto/Party/README.md).
  Also: party language, do notation, send and receive, reactive system.

## Composition

- **Turn a game bound with explicit reductions into a UC emulation statement**: [`UCFromGameC`](CatCryptCore/Crypto/UCConcrete.lean), [document](CatCryptCore/Crypto/ConcreteSecurity.md).
  Also: UC from game, lift, universal composability, concrete security.
- **Turn a statistical distance between two games into a UC emulation statement**: [`GameSdistBound`](CatCryptCore/Crypto/UCFromGame.lean).
  Also: information-theoretic, perfect security, statistical distance.
- **Realization is preserved when the environment is placed in a context**: [`EnvPullback`](CatCryptCore/Crypto/UCPullback.lean), [document](CatCryptCore/Crypto/UC.md).
  Also: composition theorem, compose simulators, parallel composition, hybrid functionality.
- **A key exchange followed by authenticated encryption realizes a secure channel**: [`stack_realizes_FSC_of`](CatCryptCore/Crypto/Messaging/SignalStackUC.lean), [document](CatCryptCore/Crypto/UC.md), [example](CatCryptCore/Crypto/AKE/TLSStackShared.lean).
  Also: protocol with sessions, record layer, F_SC, channel, handshake plus record.
- **State a realization together with the assumptions it uses and how often**: [`Construction`](CatCryptCore/Crypto/UCConstruction.lean), [document](CatCryptCore/DSL/README.md) (experimental).
  Also: named assumptions, demand, constructive cryptography, token, use count.
- **State a realization against quantum environments together with the assumptions it uses**: [`QConstruction`](CatCryptCore/Quantum/QConstruction.lean), [document](CatCryptCore/DSL/README.md) (experimental).
  Also: quantum demand, quantum UC, classical lift, named assumptions.
- **Write a protocol once as a choreography and obtain its parties by endpoint projection, with security transferred**: [`epp_uc_from_sdist`](CatCryptCore/Crypto/Choreography/EPPCorrectness.lean), [document](CatCryptCore/Crypto/Choreography/README.md) (experimental).
  Also: choreographic programming, endpoint projection, EPP, global view, concurrent choreography.
- **A compiled system realizes what its source realizes, with the same assumptions**: [`ofCompiled`](CatCryptCore/Crypto/UCConstructionCompiled.lean), [document](CatCryptCore/DSL/README.md) (experimental).
  Also: compiled by, leakage, constant time, secure compilation, compiler and UC.
- **Robust compilation of a pass, and its relation to UC emulation**: [`robustCompilation_comp`](CatCryptCore/Crypto/RCDialectica.lean), [document](CatCryptCore/DSL/README.md) (experimental).
  Also: robust hyperproperty preservation, RC, target context, back-translation, compose compiler passes.
- **Read a realization with a simulator as a functional interpretation**: [`realizesSim_iff_iSup_rsErr_le`](CatCryptCore/Crypto/UCDialecticaRealizes.lean), [document](CatCryptCore/Crypto/UC.md) (experimental).
  Also: Diller-Nahm, dialectica, robust compilation, soundness of a demand.
- **The bound of a checked game sequence as a list of assumptions**: [`bound_eq_demand`](CatCryptCore/GameLang/SeqDemand.lean), [document](CatCryptCore/GameLang/README.md) (experimental).
  Also: demand of a sequence, sum of tokens.
- **A cryptographic rule of Squirrel as a construction**: [`crypto_rule_construction_bound`](CatCryptCore/Squirrel/CryptoRule/RuleDemand.lean), [document](CatCryptCore/Squirrel/README.md) (experimental).
  Also: demand of a rule.
- **Security of a key schedule given by its derivation graph**: [`KDGraph`](CatCryptCore/Crypto/KeySchedule/Hub.lean), [document](CatCryptCore/Crypto/KeySchedule/README.md), [example](CatCryptCore/Crypto/KeySchedule/TLS.lean).
  Also: key derivation graph, HKDF, extract and expand, TLS key schedule, KDF tree.

## Time and cost

- **The running time of a program or an adversary**: [`derive_timed`](CatCryptCore/Tactics/DeriveTimed.lean), [document](CatCryptCore/Tactics/README.md).
  Also: time bound, cost, step count, complexity.
- **The running time of a reduction**: [`derive_reduction`](CatCryptCore/Tactics/DeriveReduction.lean), [document](CatCryptCore/Tactics/README.md).
  Also: time certificate, cost of a reduction, tightness.
- **Time certificates of reductions over general multi-round QROM adversaries (channels between oracle calls)**: [`mapRoundsT`](CatCryptCore/Quantum/QROM/QAdvGenTreeKind.lean), [document](CatCryptCore/Quantum/QROM/QAdvGenTreeKind.lean), [example](CatCryptCoreTest/Tactics/QAdvGenKindTest.lean) (experimental).
  Also: reference gate set, time over a reference set, costed mirror of the general KEM adversary, costed general quantum adversary, channel gate set, castGen, reRound, mapRounds, queryOne, classicalPrefix, tree kind.
- **The running time of a simulator**: [`derive_simulator`](CatCryptCore/Tactics/DeriveSimulator.lean), [document](CatCryptCore/Tactics/README.md).
  Also: simulator cost, polynomial-time simulator, activations.
- **How often a proof uses its hypotheses, and certificates that compose by use counts**: [`DillerNahm`](CatCryptCore/Container/DillerNahm.lean), [document](CatCryptCore/Container/README.md).
  Also: Diller-Nahm category, resource, extractor as realizer, proof mining.
- **A property of every algebraic or black-box algorithm**: [`D`](CatCryptCore/Complexity/D/), [document](CatCryptCore/Complexity/D/README.md).
  Also: parametricity, generic group, black-box reduction, relational parametricity.

## Refinement and code

- **A program refines another in a different language or monad**: [`wrp`](https://github.com/spitters/refinement-wp/blob/main/RefinementWP/WRP.lean), [document](CatCryptCore/Refinement/README.md).
  Also: simulation, data refinement, vertical and horizontal pasting, wrp.
- **A Hoare triple with an error or a cost, with framing**: [`xmvcgen`](CatCryptCore/XDijkstra/XMvcgen.lean), [document](CatCryptCore/XDijkstra/README.md).
  Also: graded weakest precondition, expected cost, separating product.
- **Connect extracted Rust to a security theorem**: [`BertieHom`](CatCryptCore/Crypto/TLS/Bertie/Hom.lean), [document](CatCryptCore/Crypto/TLS/README.md), [example](CatCryptCore/Crypto/TLS/Bertie/ExtractedGameSim.lean).
  Also: record of encodings, hom record, simulation of extracted code, hax, implementation security.
- **Invariant of an extracted counted loop**: [`foldRange_induct_nat`](https://github.com/spitters/hax-lean/blob/main/HaxLean/FoldRangeNat.lean).
  Also: foldRange, loop invariant, induction on the step count, loop over blocks, hax, foldRange_pres_bounded, size_foldRange_of_step, foldRange_read_agree, foldRange_read_update, foldRange_read_add, foldRange_map_nat, foldRange_prod, foldRange_snd_iter.
- **Transfer a theorem along a change of representation**: [`RelatedFun`](https://github.com/spitters/ParamTransfer/blob/main/Transfer/Base/RelatedFun.lean).
  Also: data representation, encoding of types, parametricity transfer, words and integers.
- **Pack bits or integers into machine words and back**: [`bitsNat`](CatCryptCore/Crypto/WordCodec.lean).
  Also: bit packing, limb encoding, byte array, codec.
- **Read a one-bit write into a packed word array**: [`bitAt_update_bit`](CatCryptCore/Crypto/WordCodecWrite.lean).
  Also: bit write, set a bit, or into a word, xor into a word, bit packing loop.
- **Closed form of an extracted counted loop read through a reader (array entry, bit of a word array)**: [`foldRange_read_write`](CatCryptCore/Crypto/FoldRangeRead.lean).
  Also: foldRange, loop invariant, read after write, slot fill, accumulate into an array, xor into bits, Finset sum of a loop, foldRange_read_write, foldRange_read_add_finset, foldRange_getElem?_write, foldRange_bitAt_write, foldRange_bitAt_xor.
- **Machine or low-level code computes a mathematical function**: [`Corres`](https://github.com/spitters/catcrypt-compiler/blob/master/CatCrypt/Crypto/SecureCompilation/Ascent/Corres.lean).
  Also: verified compiler, correctness of assembly, lifting, decompilation.
- **Relate a function over machine words and byte buffers to the extracted function over integers**: [`hax_fold`](CatCryptCore/Hax/WordSquares.lean), [document](CatCryptCore/Hax/WordSquares.lean), [example](CatCryptCore/Hax/WordSquares.lean) (experimental).
  Also: UInt64, ByteArray, representation change, hax_fold, counted loop, hax extraction.

## Quantum

- **Reprogram a quantum random oracle at a measured point**: [`measure_reprogram`](CatCryptCore/Quantum/QROM/MeasureReprogram.lean), [document](CatCryptCore/Quantum/README.md).
  Also: measure and reprogram, QROM, superposition queries, quantum Fiat-Shamir.
- **A quantum adversary distinguishes only by querying a hidden point**: [`O2HTheorem`](CatCryptCore/Quantum/QROM/O2HTheorem.lean), [document](CatCryptCore/Quantum/README.md).
  Also: O2H, semi-classical oracle, puncturing.
- **Two quantum systems agree until a classical flag is set**: [`QRealizesUpToBad`](CatCryptCore/Quantum/QRealizesUpToBad.lean).
  Also: identical until bad, quantum distinguisher.
- **Realization against quantum environments**: [`QRealizesQB`](CatCryptCore/Quantum/QPullbackCascade.lean), [document](CatCryptCore/Crypto/UC.md).
  Also: quantum universal composability, quantum distinguisher, quantum reactive system.
- **A signature scheme realizes the signature functionality with quantum oracle access**: [`qRealSig_realizesSimQB_qFSig_eufcma`](CatCryptCore/Crypto/Signatures/FSigQROMLayerB.lean).
  Also: F_SIG, ideal signatures, UC signature.
- **A QROM adversary that makes classical oracle queries before running a quantum distinguisher**: [`prOutMRGen_classicalPrefix`](CatCryptCore/Quantum/QROM/MRGenClassicalPrefix.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: classical queries, oracle prefix, QROM reduction computing hash values classically.
- **Move a classical draw of a challenger between its activations, against environments with quantum memory**: [`qviewQ_drawT_eq`](CatCryptCore/Quantum/QROM/LazyExchangeMem.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: lazy sampling, presampling, draw exchange, intertwiner, exact square, environment with memory, stopped flag.
- **Average over a uniformly random function for environments with quantum memory against a challenger on the compressed oracle**: [`qrunQ_signDrawSys_eq_sample`](CatCryptCore/Quantum/QROM/ProtocolAdaptiveMem.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: compressed oracle, decompression, random function average, Zhandry Lemma 4, signer without write, classical draw after a signer.
- **Turn an environment with quantum memory and a final test into a multi-round circuit adversary with the same acceptance**: [`prOutMRGen_stratGenR`](CatCryptCore/Quantum/QROM/StratGenRounds.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: tested challenge, strategy to circuit adversary, acceptance measurement, classical control of the environment, QStratAcc, general multi-round adversary.
- **Change the round outcomes and answers of a general multi-round QROM adversary**: [`prOutMRGen_mapRounds`](CatCryptCore/Quantum/QROM/MRGenMapRounds.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: mapRounds, coarse round, relabelled rounds, combiner, round alphabet.
- **Bound the gap of weighted averages over a chain of hops, some hops bounded pointwise**: [`absDiff_avg_chain_le`](CatCryptCore/Quantum/AbsDiffAvgChain.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: hop chain on averages, weighted average gap, hybrid over a random table, triangle inequality on averages, absDiff of sums.
- **Compare a late challenger with an early challenger that agrees with a third system off a flag; bound the views by a potential**: [`sidist_qviewQ_late_early_le`](CatCryptCore/Quantum/QROM/LazyExchangeFlag.lean), [document](CatCryptCore/Quantum/README.md) (experimental).
  Also: early draw, late draw, lazy exchange, flag mass, compressed oracle, diamond distance of views.
