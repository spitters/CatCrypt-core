# The party language

A party of a protocol is written as a program; its meaning is a reactive system, and a protocol
is the composite of the systems of its parties. Classical parties are
[`Party.Prog E O α`](Prog.lean), parties that call subroutines are programs on a sum interface
([`Call`](Call.lean)), and quantum parties are [`Party.QPartyProg R E O α`](QProg.lean) with qubit
ports. All are instances of one program tree [`Party.ProgE Op E O α`](ProgE.lean) over an effect
signature `Op`, interpreted through an effect handler. The two phases of an activation, the monad
laws and the parallel composition are stated once for every lawful handler, and a map of effect
signatures carries programs from one language to another.

## Programs and their denotation

A program returns, waits for the next activation (`recv`), emits the output of the current
activation (`send o`), samples or fails. Programs form a monad, so a party is written in `do`
notation. The denotation is a reactive system whose state is the residual program: an activation
on `e` performs the samples up to the next `recv`, feeds it `e`, performs the samples up to the
next `send o` and stops with output `o`. An unbounded session is a loop `Prog.loopSys body s₀`
which, when every iteration is one activation, is step-equivalent to the system with the
iteration as its step ([`Prog.lean`](Prog.lean)).

## Composition and wiring diagrams

The parallel composition of programs denotes the parallel composition of systems
([`Prog.toSys_par`](Compose.lean)). In the Int construction on systems, the class of `par p q` is
the tensor of the classes, so wiring of program parties
is wiring in the Int construction and in the open theory `loopOpenTheory`.

A wiring diagram of party programs is a term built from generators by identities, sequence,
tensor, the structure maps of a symmetric monoidal category and the trace. For a traced symmetric
monoidal category `C` and a denotation of the generators, the diagrams modulo equality of their
denotations form a traced symmetric monoidal category, and the denotation is a faithful strict
traced symmetric monoidal functor into `C` ([`Diag.hom_ext`](Category.lean)). In the classical
instance the generators are party programs denoted in `SysCat`; in the quantum instance they are
quantum party programs denoted in `QSysCat R`. Two programs are equal in the category exactly
when their denotations are step-equivalent.

## Subroutine calls

A party with outer events `E`, outer outputs `O`, calls `Q` and answers `A` is a program on
`E ⊕ A` and `Q ⊕ O`; its denotation is a multi-call hybrid. An embedding of states between two
multi-call hybrids makes them step-equivalent with every subroutine, and the loop theorem derives
the embedding from per-step hypotheses on the body ([`Call.lean`](Call.lean)).

## Port typing, opacity and unwinding

Port typing, information flow and opacity are theorems over the syntax of programs
([`Derived`](Derived.lean)). Port typing is kept by the states of the denotation. A program related
to itself by the view relation of a public view `V` has that relation as an unwinding relation of
its denotation, so the denotation is opaque for `V` ([`Prog.toSys_opaque`](Derived.lean)). Opacity
transfers from a system on the sum interface of a multi-call simulator to its multi-hybrid
([`UnwindingTransfer.lean`](UnwindingTransfer.lean)), by the fact that a coupling preserves total
mass.

## Relational program logic and refinement

The relational triple `Prog.RelTriple V RA p p'` relates two programs under a public view `V`:
equal shapes of receives and sends, outputs related by `V.out`, continuations at events related by
`V.ev`, samples coupled exactly, and returns related by `RA`. The judgment is the relator of
programs at exact couplings ([`Prog.relTriple_iff_relProg`](RelatorRelational.lean)). The
activations of related programs are coupled, and for the equality view the triple is a coupling
bisimulation of the denotations, which gives step equivalence. Related programs emulate one
another in every context of `loopOpenTheory`, and emulation is closed under parallel composition
and wiring ([`RelTriple.emulatesΩ_wire`](Relational.lean)). The party that sends `m + k` for a
fresh uniform key `k` emulates the ideal channel that sends a fresh uniform ciphertext
([`OTPProg.otp_emulatesΩ`](Relational.lean)).

A loop whose iterations read their state only through an abstraction `g` refines the loop of the
abstract body on the `g`-images: step equivalence, equal views and realization at distance `0`.
Two loops that receive one event and dispatch on it are coupled when their branches at each event
are related ([`Refinement.lean`](Refinement.lean)).

## Side conditions by `party_derive`

The tactic [`party_derive`](../../Tactics/PartyDerive.lean) proves the side conditions of a
concrete program by descent over its term: the sampling structure, the port typing, the
information-flow relation of a program without receives and sends, and a time bound
`ProgE.Bound w p t P`, at a given `t` or at a bound it reads off the program.

## Protocols

The authenticated key-exchange functionality `F_AKE`, after Canetti and Krawczyk, with adversarial
key delivery, corruption and an unlinked delivery, written as a loop of one activation per event
is step-equivalent to the hand-written functionality ([`FAKE.lean`](Protocols/FAKE.lean)).

X3DH realizes `F_AKE` with uniform keys behind a simulator written as a program, which keeps a
copy of the real state, draws the secrets itself and delivers keys through `F_AKE`, with the
advantage of the oracle-game reduction as bound ([`X3DH.x3dh_realizesSim_prog`](Protocols/X3DH.lean)).
The opacity and the graded time bound of the simulator are derived from the program.

PQXDH, X3DH with a post-quantum KEM prekey whose shared secret enters the key derivation,
realizes `F_AKE` in the same way ([`PQXDH.pqxdh_realizesSim_prog`](Protocols/PQXDH.lean)); its
simulator program also draws every KEM key pair and is step-equivalent to the hand-written
simulator.

## Quantum programs and qubit ports

A quantum party on the register `R` has the classical ports of `Party.Prog`, and its operation
`opN q k` applies a subinstrument on `R` and continues with the classical outcome; gates,
measurements, preparations and sampling are such operations. The denotation is a quantum reactive
system of the [quantum system category](../../Quantum/README.md) ([`QPartyProg.toQRSys`](QProg.lean)),
the loop of one-activation iterations is step-equivalent to the system with the iteration as its
step, and parallel composition denotes the monoidal
product ([`QPartyProg.toQRSys_par`](QProg.lean)). A program on `M` framed to `M × N` acts by the
identity on `N`, and framing commutes with the denotation.
Qubit ports move ownership of a factor: `QPartyProg.sendQ` emits an output with a factor and continues
on the remaining register, `QPartyProg.recvQ` receives one. Linearity is enforced by the register type,
and every operation is completely positive, so no step copies the state of a factor. The real
world of the reactive quantum one-time pad is the loop of such a program.

The weakest precondition `QPartyProg.wp p e V` of an activation is the expected value of the
postcondition effects `V` after the denotation of the activation
([`QProgWP.lean`](QProgWP.lean)). It satisfies the bind rule and the frame rule for
programs framed on one factor of the register, and the loop
rule of partial correctness from an invariant holds for the unbounded loop, by Scott induction
([`QPartyProg.loopQSys_pcorrect`](QProgWP.lean)).

A classical program lifts to the quantum system `ClassicalLiftSys.toQSys p`, and its quantum
interpreter is that lift ([`ClassicalLiftSys.lean`](../../Quantum/ClassicalLiftSys.lean)).

## Time certificates

The costed form of a program carries ticks; its erasure removes them, and the costed handler on a
costed program is the handler on the erased program ([`Timed.lean`](Timed.lean)).
`ProgE.Bound w p t P` bounds the cost of every path of `p` by `t` under the weights `w` of the
effect operations, and composes along `bind`. A loop body that
at a state of invariant `i` costs at most `a + b * i` has a graded bound, and `q` iterations cost
at most `q * a + b * (q * (q - 1) / 2)` ([`ProgE.LoopBoundGraded.iterate_time_le`](Timed.lean)). A
simulator whose state grows with the activations, such as a lazily sampled table, has the same
graded time bound at the level of multi-call hybrids
([`UCSimulatorCostGraded.lean`](../UCSimulatorCostGraded.lean)).
