# Quantum programs, distances, systems and random oracles

`CatCryptCore/Quantum/` develops quantum programs as instruments on finite matrices, the order and
categorical structure of quantum reactive systems, quantum universal composability on top of
them, and security proofs in the quantum random oracle model.

## Foundations

Instruments and channels on finite matrices are developed with the trace norm
([`TraceNorm.lean`](TraceNorm.lean)), completely positive maps ([`CPMap.lean`](CPMap.lean)),
measurements, tensor products and positivity of Kronecker products
([`KroneckerPSD.lean`](KroneckerPSD.lean)). A map is completely positive exactly when its Choi
matrix is positive semidefinite, which gives its Kraus form
([`ChoiKraus.lean`](ChoiKraus.lean)); the partial trace and the Stinespring dilation with its
purification complete the toolbox ([`Stinespring.lean`](Stinespring.lean)).

## Distances

Quantum instruments form a `UCMonad` with the distinguishing distance `qdist`. The diamond norm
gives a distance [`qdistDiamond`](../Crypto/UCMonad/DiamondNorm.lean), a metric above `qdist` and
above the distance of completely positive distinguishers, stable under local operations.
Emulation up to diamond distance [`QUCEmulatesDiamond`](../Crypto/UCMonad/DiamondNorm.lean) is a
preorder with additive error, preserved by sequential composition on either side and by
tensoring with a fixed instrument, and gives `UCEmulates` with the adversary as simulator
([`DiamondEmulation.lean`](../Crypto/UCMonad/DiamondEmulation.lean)). Classical
sub-distributions embed with equality of the classical and the quantum distance
([`ClassicalEmbed.lean`](ClassicalEmbed.lean)), and [`QRHL.lean`](QRHL.lean) is the quantum
relational Hoare logic.

## Selinger's order on subinstruments

Subinstruments are ordered branchwise by complete positivity of the difference, after Selinger
([Towards a quantum programming language, MSCS 2004](https://doi.org/10.1017/S0960129504004256),
§3.3). The order is an ω-complete partial order whose suprema are pointwise limits of branches
([`instOmegaCompletePartialOrder`](SubInstrumentOrder.lean)), and sequencing is monotone and
commutes with suprema of chains in each argument. The quantum while loop is the supremum of its
bounded unfoldings. Properties of such suprema are proved by Scott induction
([`ScottInduction.lean`](../Tactics/ScottInduction.lean), driven by `scott_induction`).

## Program logics

Quantum Hoare logic follows Ying: predicates are effects, and `{P} C {Q}` holds when the sum over
outcomes of the Heisenberg duals of the postconditions lies below `P` in the Löwner order
([`qHoare`](QHL.lean), with sequencing [`qhl_seq`](QHL.lean) and framing
[`qhl_frame`](QHL.lean)). The trace of the weakest precondition against an input state is the
probability that the postcondition measurement accepts the output
([`wpQComp_adequacy`](EffectWP.lean)). The relational judgment [`qRHoare`](RelationalWP.lean)
replaces couplings of distributions by states on the tensor product with the given partial traces
and support in the range of a projector, with rules for unitaries, synchronised measurements and
shared draws ([`qRHoare_unitary`](RelationalRules.lean)). Its graded form allows sub-couplings
whose trace deficits sum to at most `ε`; grades add under sequencing
([`qRHoareApprox_qbind`](ApproxRelational.lean)), and grade zero is the exact judgment
([`qRHoareApprox_zero_iff`](ApproxRelational.lean)).

## Quantum reactive systems

A quantum reactive system has a classical state and acts on a register shared with the
environment; an activation is a subinstrument on the register whose outcome is the new state and
the output. Systems modulo step equivalence form the category `QSysCat`. Its composition is the
cascade, its monoidal product `⊕` on ports is parallel composition, and its trace is the
unbounded loopback, the supremum of the fuel-bounded feedback runs. The trace axioms hold, and
`QSysCat` is a traced symmetric monoidal category
([`QSysCat.tracedCategory`](QSysCat.lean)).

The tensor `⊗` of systems on different registers frames each step by the identity on the other
register; `A ⊗ (−)` is traced, which is Selinger's condition (§6.6), and the tensor satisfies the
interchange laws with composition and `⊕` ([`QSysCatTensor.lean`](QSysCatTensor.lean)). The
variant `QSysPriv` gives every morphism a private register and is symmetric monoidal for `⊕` and `⊗`
([`QSysPrivMul.symmetricCategory`](QSysCatPrivate.lean)). The Int construction of `QSysCat` is an
open theory in the sense of PolyFun ([`QOpenTheory.qOpenTheory_hasPlugWireFactor`](QSysCatOpenTheory.lean)),
and emulation `EmulatesΩ` through tests on the bit boundary is preserved by composition, parallel
composition and wiring ([`QSysCatOpenTheory.lean`](QSysCatOpenTheory.lean)). It is the
instance at distance `0` of the quantitative emulation `EmulatesObs`, which is a preorder with
bounds that add ([`OpenTheoryObs.lean`](../Crypto/OpenTheoryObs.lean)).

## Classical lift

A sub-distribution is the diagonal subinstrument, and a classical reactive system lifts to a
quantum one with the same classical state ([`ClassicalLiftSys.liftSys`](ClassicalLiftSys.lean)).
The lift preserves parallel composition and, for heap-independent systems, the cascade and the
unbounded loopback; on heap-independent systems it is a strong monoidal, braided functor that
preserves the trace ([`liftCoreMonoidal`](ClassicalLiftFunctor.lean)).
A classical realization at distance `ε` bounds the diamond distance of the quantum views of the
lifts by `ε`, and classical
realization is equivalent to quantum realization of the lifts
([`quc_liftQSys_iff_realizes`](ClassicalLiftReflect.lean)).

Transport along a map of systems and tests that preserves cascade with a test and the observation
carries classical realization, quantum realization and testing equivalence to the image systems
([`UCTransport.lean`](../Crypto/UCTransport.lean)), after Broadbent and Karvonen.

## Quantum UC

`QRealizes R I ε` bounds the diamond distance between the views of a system `R` and an ideal
system `I` against every environment, and `QRealizesSim` does so behind a simulator; both are
transitive with added errors ([`QRealizes.lean`](QRealizes.lean)). Environments and simulators
may hold private quantum registers that persist across activations
([`QRealizesMem.lean`](QRealizesMem.lean)).

The quantum one-time pad realizes the secure quantum channel, which leaks the length of the
message and lets the adversary drop it, at distance `0` behind a simulator that answers a theft
with a uniformly random Pauli operator ([`QOTPReactive.qotp_realizesSim`](QOTPReactive.lean)).
Over an insecure channel it realizes the confidential channel with Pauli tampering at distance
`0` behind a simulator that holds halves of EPR pairs and measures in the Bell basis on delivery
([`QOTPInsecure.qotpInsecure_realizesSimQ`](QOTPInsecure.lean)), through the four-point identity
of the Pauli operators. The real world is the loop of
a quantum party program of the [party language](../Crypto/Party/README.md).

## Composition law

Realization is preserved along environment pullbacks: a map of quantum systems with a map of
environments in the opposite direction such that the view of an environment against the image of
a system is the view of its reduced environment against the system. With bounds that depend on
the environment, a pullback maps a realization with bound `b` to one of the images with bound
`b ∘ F.pull` ([`QEnvPullback.realizes_map`](QPullback.lean)), and a context with two holes is two
pullbacks and transitivity. The composition theorems for the cascade
([`QRealizesQB.cascade`](QPullbackCascade.lean)), parallel composition
([`QRealizesQB.par`](QPullbackPar.lean)), bounded feedback
([`QRealizesQB.loopback`](QPullbackFeedback.lean)) and attached adversaries
([`QPullbackAdversary.lean`](QPullbackAdversary.lean)) are instances. A dummy-adversary theorem
shows that realization of the ideal system behind a simulator gives emulation against every
adversary ([`qucEmulatesSysB_of_realizes`](QPullbackAdversary.lean)). The classical composition
law of which these are the quantum analogues is
[`UCPullback`](../Crypto/UCPullback.lean).

## Quantum random oracles

The directory [`QROM/`](QROM) proves security statements against quantum adversaries that query a
random oracle in superposition.

- Semi-classical one-way to hiding holds for every mixed initial state
  ([`o2h_semiclassical_mixed`](QROM/O2HTheorem.lean)) and for multi-round adversaries whose local
  operations are arbitrary completely positive trace-preserving maps
  ([`o2h_semiclassical_gen`](QROM/O2HGeneral.lean)), through a unitary dilation that keeps the
  acceptance probability.
- Measure-and-reprogram holds for a single reprogrammed point
  ([`measure_reprogram`](QROM/MeasureReprogram.lean)).
- Zhandry's compressed oracle gives the same output probabilities as the standard oracle
  ([`prOut_compressed_eq`](QROM/CompressedOracle.lean)) and holds at most `q` database entries
  after `q` queries ([`runCmp_database_le`](QROM/CompressedOracleLocal.lean)).
- Against environments with a quantum memory, a challenger on the compressed oracle is the average over a uniform function of its classical form ([`qrunQ_signDrawSys_eq_sample`](QROM/ProtocolAdaptiveMem.lean)); a classical draw moves between activations when the steps form exact squares along the draw ([`qviewQ_drawT_eq`](QROM/LazyExchangeMem.lean), [`qviewQ_drawT_eq_on`](QROM/LazyExchangeInv.lean)); and an environment with a final test is a general multi-round adversary with the same acceptance ([`accept_fixedSys_eq_chalAcc`](QROM/ChalAccTest.lean), [`prOutMRGen_stratGenR`](QROM/StratGenRounds.lean)). General multi-round adversaries have costed forms and time certificates ([`QAdvGenTreeKind`](QROM/QAdvGenTreeKind.lean)).
- The directory also contains the search bound, quantum KEM games with classical decapsulation
  queries, the normal form of adversaries, the Fiat-Shamir and hash-and-sign signature proofs and
  the game hops of the Fujisaki-Okamoto transform with implicit rejection.

## Protocols over these foundations

One-out-of-two oblivious transfer from BB84-encoded qubits and ideal commitments emulates the ideal
functionality against environments with quantum memory, at a distance that is a closed form in the
protocol parameters: [the oblivious transfer](../Crypto/QuantumOT/README.md). Key distribution over
the same rounds states its secrecy against an eavesdropper holding a quantum register
([`bb84_key_secrecy`](BB84KeySecrecy.lean)).
