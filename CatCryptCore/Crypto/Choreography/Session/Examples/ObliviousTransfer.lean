/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.ProjectionConsistency

/-!
# The oblivious-transfer family as synchronous session models

This file internalises the message flow of four two-party oblivious-transfer
(OT) protocols as **synchronous session-type models** on the matched fragment
of `Session/ProjectionConsistency.lean`, and proves each one realisable /
deadlock-free. The four variants are:

* **Ideal 1-out-of-2 OT** (`ObliviousTransferAtomic.lean`) — receiver→sender
  choice bit, then sender→receiver chosen message.
* **Simplest OT** (Chou–Orlandi, `SimplestOTChorAtomic.lean`) — sender→receiver
  Diffie–Hellman element `A`, then receiver→sender element `B`.
* **Dual-Mode OT** (Peikert–Vaikuntanathan–Waters, `DualModeOTChorAtomic.lean`)
  — a single sender→receiver ciphertext-pair flight.
* **IKNP OT extension** (Ishai–Kilian–Nissim–Petrank, `IKNPChorAtomic.lean`) —
  receiver→sender base-OT pair, then sender→receiver extended output.

For each variant we give a session-model choreography over the trivial two-party
configuration `otSessionCfg`, capturing exactly the protocol's *message flow* as
a sequence of matched `sendRecv` exchanges between party `0` and party `1`, prove
it `Linear`, and derive realisability (`projFamily_linear_reaches`): the projected
family reaches an `AllDone` assignment via synchronous `GStep`s, so each session
is a deadlock-free, realisable two-party session.

## Scope

These are **synchronous** session-type models of each OT variant's *message
flow* (the matched send/receive exchanges), giving deadlock-freedom /
realisability at the session level. The local computation each `*ChorAtomic`
interleaves between exchanges (sampling DH exponents, running the ideal OT
evaluation, running the PRG-based extension) is transparent to the session view,
so it is omitted here: only the number and direction of the wire exchanges are
modelled, over the trivial message type. Relating a model to the exact
`*ChorAtomic` — which uses the atomic `localOp`/`send`/`receive` operations and
may decouple a `send` from its matching `receive` — is a synchronous abstraction,
not a claim of definitional equality.

## References

* Peikert, Vaikuntanathan, Waters. *A Framework for Efficient and Composable
  Oblivious Transfer.* CRYPTO 2008.
* Chou, Orlandi. *The Simplest Protocol for Oblivious Transfer.* LATINCRYPT 2015.
* Ishai, Kilian, Nissim, Petrank. *Extending Oblivious Transfers Efficiently.*
  CRYPTO 2003.
* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

/-! ## The trivial two-party session configuration

Every OT variant is a two-party protocol between a sender and a receiver. Since
the session view abstracts away message content and local computation, we model
all four over one configuration: two parties, a trivial (`Unit`) wire-message
type, and a trivial per-party local signature (`trivialLocalSig`, from
`Session/Projection.lean`). -/

/-- The trivial two-party session configuration used by every OT variant:
sender = party `0`, receiver = party `1`, trivial messages, trivial locals. -/
abbrev otSessionCfg : ChoreoConfig' where
  numParties := 2
  Msg := Unit
  LocalSig := fun _ => trivialLocalSig

/-- Party `0`. In each `*ChorAtomic` this is the sender, except in IKNP where
party `0` is the receiver. -/
abbrev party0 : Party' otSessionCfg := 0

/-- Party `1`. In each `*ChorAtomic` this is the receiver, except in IKNP where
party `1` is the sender. -/
abbrev party1 : Party' otSessionCfg := 1

/-! ## Ideal 1-out-of-2 OT

Flow (`ObliviousTransferAtomic.lean`): the receiver (party `1`) sends its choice
bit to the sender (party `0`); the sender then sends the chosen message back to
the receiver. Two matched exchanges. -/

/-- Session model of ideal 1-out-of-2 OT: receiver→sender choice, then
sender→receiver chosen message. -/
def otSession : ChoreoProg otSessionCfg Unit :=
  sendRecv party1 party0 () (sendRecv party0 party1 () (.ret ()))

/-- The ideal-OT session is `Linear`. -/
theorem ot_session_linear : Linear otSession :=
  .step party1 party0 (by decide) () _
    (.step party0 party1 (by decide) () _ (.ret ()))

/-- **Deadlock-free ideal OT.** The projected family of the ideal-OT session
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem ot_session_reaches (D : Defaults otSessionCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p otSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D otSession ot_session_linear

/-! ## Simplest OT (Chou–Orlandi)

Flow (`SimplestOTChorAtomic.lean`): the sender (party `0`) sends the DH element
`A` to the receiver (party `1`); the receiver then sends the element `B` back.
Two matched exchanges. -/

/-- Session model of Simplest OT: sender→receiver `A`, then receiver→sender `B`. -/
def simplestOTSession : ChoreoProg otSessionCfg Unit :=
  sendRecv party0 party1 () (sendRecv party1 party0 () (.ret ()))

/-- The Simplest-OT session is `Linear`. -/
theorem simplestOT_session_linear : Linear simplestOTSession :=
  .step party0 party1 (by decide) () _
    (.step party1 party0 (by decide) () _ (.ret ()))

/-- **Deadlock-free Simplest OT.** The projected family of the Simplest-OT
session reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem simplestOT_session_reaches (D : Defaults otSessionCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p simplestOTSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D simplestOTSession simplestOT_session_linear

/-! ## Dual-Mode OT (Peikert–Vaikuntanathan–Waters)

Flow (`DualModeOTChorAtomic.lean`): the sender (party `0`) computes the
ciphertext pair and ships it to the receiver (party `1`) in a single flight. One
matched exchange. -/

/-- Session model of Dual-Mode OT: a single sender→receiver ciphertext-pair
flight. -/
def dualModeOTSession : ChoreoProg otSessionCfg Unit :=
  sendRecv party0 party1 () (.ret ())

/-- The Dual-Mode-OT session is `Linear`. -/
theorem dualModeOT_session_linear : Linear dualModeOTSession :=
  .step party0 party1 (by decide) () _ (.ret ())

/-- **Deadlock-free Dual-Mode OT.** The projected family of the Dual-Mode-OT
session reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem dualModeOT_session_reaches (D : Defaults otSessionCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p dualModeOTSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D dualModeOTSession dualModeOT_session_linear

/-! ## IKNP OT extension (Ishai–Kilian–Nissim–Petrank)

Flow (`IKNPChorAtomic.lean`): here party `0` is the *receiver* and party `1` is
the *sender*. The receiver runs the base OTs and sends the pair to the sender;
the sender runs the PRG-based extension and sends the extended output back. Two
matched exchanges. -/

/-- Session model of IKNP OT extension: receiver(`0`)→sender(`1`) base-OT pair,
then sender(`1`)→receiver(`0`) extended output. -/
def iknpSession : ChoreoProg otSessionCfg Unit :=
  sendRecv party0 party1 () (sendRecv party1 party0 () (.ret ()))

/-- The IKNP session is `Linear`. -/
theorem iknp_session_linear : Linear iknpSession :=
  .step party0 party1 (by decide) () _
    (.step party1 party0 (by decide) () _ (.ret ()))

/-- **Deadlock-free IKNP OT extension.** The projected family of the IKNP session
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem iknp_session_reaches (D : Defaults otSessionCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p iknpSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D iknpSession iknp_session_linear

end CatCrypt.Crypto.Choreography.Session.Examples
