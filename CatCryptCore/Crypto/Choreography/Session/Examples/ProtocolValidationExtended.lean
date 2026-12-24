/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Examples.ProtocolValidation
public import CatCryptCore.Crypto.Choreography.Session.Examples.MiscProtocols

/-!
# Communication-structure checks for the two-party handshakes

Communication-structure checks for the two-party linear handshakes whose session
models live in `Examples/SecureChannels.lean`: WireGuard, SSH transport, CPace
(two-flight, `send · recv · done` for the initiator), and EDHOC (three-flight,
`send · recv · send · done`).

Each theorem projects the protocol's session model to one party and checks the
projected `MProto` against the expected `SessionShape` list — the payload-erased
head-constructor sequence with counterparties. Because `matchesShape` computes,
the check is a decidable `Bool`: a wrong direction, counterparty, or flight count
evaluates to `false`, so the `= true` theorem would not compile. This is the
per-party mirror of the Rust `typestate_fsm` FSMs: the type checker enforces the
same transition ordering in Rust that these theorems pin in the session model.

## Scope

These check the **communication structure** (message count, direction, order,
counterparty). The cryptographic values on the wire are opaque here and are
checked by the KAT layer over the extracted primitives.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session

/-! ## Two-flight handshakes (WireGuard, SSH, CPace)

All three share the Noise-IK shape: the initiator (party `0`) sends flight 1 and
receives flight 2 (`send · recv · done`); the responder (party `1`) receives
flight 1 and sends flight 2 (`recv · send · done`). -/

/-- Expected initiator pattern for a two-flight handshake: send to the responder,
receive, done. -/
def expectedTwoFlightInitiator : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.send p2_1, SessionShape.recv p2_1, SessionShape.done]

/-- Expected responder pattern for a two-flight handshake: receive from the
initiator, send, done. -/
def expectedTwoFlightResponder : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.recv p2_0, SessionShape.send p2_0, SessionShape.done]

/-- **Right protocol — WireGuard initiator.** `send message-1 → recv message-2 → done`. -/
theorem wireGuard_initiator_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 wireGuardSession)
      expectedTwoFlightInitiator = true := by
  unfold wireGuardSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — WireGuard responder.** `recv message-1 → send message-2 → done`. -/
theorem wireGuard_responder_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 wireGuardSession)
      expectedTwoFlightResponder = true := by
  unfold wireGuardSession expectedTwoFlightResponder
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — SSH client.** `send c_pub → recv s_pub → done`. -/
theorem ssh_client_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 sshSession)
      expectedTwoFlightInitiator = true := by
  unfold sshSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — SSH server.** `recv c_pub → send s_pub → done`. -/
theorem ssh_server_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 sshSession)
      expectedTwoFlightResponder = true := by
  unfold sshSession expectedTwoFlightResponder
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — CPace initiator.** `send g_x → recv g_y → done`. -/
theorem cpace_initiator_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 cpaceSession)
      expectedTwoFlightInitiator = true := by
  unfold cpaceSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — CPace responder.** `recv g_x → send g_y → done`. -/
theorem cpace_responder_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 cpaceSession)
      expectedTwoFlightResponder = true := by
  unfold cpaceSession expectedTwoFlightResponder
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Three-flight handshake (EDHOC)

EDHOC is `I→R`, `R→I`, `I→R`: the initiator's pattern is `send · recv · send ·
done`, the responder's is `recv · send · recv · done`. The extra flight (vs the
two-flight handshakes) is exactly what distinguishes the shapes. -/

/-- Expected EDHOC initiator pattern: send `g_x`, receive `(g_y, ct_3)`, send
`ct_4`, done. -/
def expectedEdhocInitiator : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.send p2_1, SessionShape.recv p2_1, SessionShape.send p2_1,
    SessionShape.done]

/-- Expected EDHOC responder pattern: receive `g_x`, send `(g_y, ct_3)`, receive
`ct_4`, done. -/
def expectedEdhocResponder : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.recv p2_0, SessionShape.send p2_0, SessionShape.recv p2_0,
    SessionShape.done]

/-- **Right protocol — EDHOC initiator.** `send g_x → recv (g_y,ct_3) → send ct_4 → done`. -/
theorem edhoc_initiator_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 edhocSession)
      expectedEdhocInitiator = true := by
  unfold edhocSession expectedEdhocInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — EDHOC responder.** `recv g_x → send (g_y,ct_3) → recv ct_4 → done`. -/
theorem edhoc_responder_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 edhocSession)
      expectedEdhocResponder = true := by
  unfold edhocSession expectedEdhocResponder
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- The two-flight shape (missing EDHOC's third `ct_4` send) does not match the
initiator's projected session: the check pins the flight count as well as the
head constructor. -/
theorem edhoc_wrong_flightcount_rejected (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 edhocSession)
      expectedTwoFlightInitiator = false := by
  unfold edhocSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## OT-family (IKNP OT-extension, dual-mode OT)

Over `otSessionCfg`. IKNP is two-flight `party0 → party1 → party0` (setup then
transfer): `party0` runs `send · recv · done`, `party1` runs `recv · send ·
done`. Dual-mode base OT is one flight `party0 → party1`. -/

/-- Expected IKNP sender pattern: send setup to `party1`, receive transfer, done. -/
def expectedIknpSenderSession : List (SessionShape (Party' otSessionCfg)) :=
  [SessionShape.send party1, SessionShape.recv party1, SessionShape.done]

/-- Expected IKNP receiver pattern: receive setup from `party0`, send transfer, done. -/
def expectedIknpReceiverSession : List (SessionShape (Party' otSessionCfg)) :=
  [SessionShape.recv party0, SessionShape.send party0, SessionShape.done]

/-- **Right protocol — IKNP sender.** `send setup → recv transfer → done`. -/
theorem iknp_sender_shape (D : Defaults otSessionCfg) :
    matchesShape (V := Unit) (projProto D party0 iknpSession)
      expectedIknpSenderSession = true := by
  unfold iknpSession expectedIknpSenderSession
  rw [projProto_sendRecv_sender D party0 party1 (by decide)]
  rw [projProto_sendRecv_receiver D party1 party0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — IKNP receiver.** `recv setup → send transfer → done`. -/
theorem iknp_receiver_shape (D : Defaults otSessionCfg) :
    matchesShape (V := Unit) (projProto D party1 iknpSession)
      expectedIknpReceiverSession = true := by
  unfold iknpSession expectedIknpReceiverSession
  rw [projProto_sendRecv_receiver D party0 party1 (by decide)]
  rw [projProto_sendRecv_sender D party1 party0 (by decide)]
  simp only [projProto_ret]; rfl

/-- Expected dual-mode OT `party0` pattern: one send, done. -/
def expectedDualModeP0Session : List (SessionShape (Party' otSessionCfg)) :=
  [SessionShape.send party1, SessionShape.done]

/-- Expected dual-mode OT `party1` pattern: one recv, done. -/
def expectedDualModeP1Session : List (SessionShape (Party' otSessionCfg)) :=
  [SessionShape.recv party0, SessionShape.done]

/-- **Right protocol — dual-mode OT `party0`.** Single `send → done`. -/
theorem dualMode_p0_shape (D : Defaults otSessionCfg) :
    matchesShape (V := Unit) (projProto D party0 dualModeOTSession)
      expectedDualModeP0Session = true := by
  unfold dualModeOTSession expectedDualModeP0Session
  rw [projProto_sendRecv_sender D party0 party1 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — dual-mode OT `party1`.** Single `recv → done`. -/
theorem dualMode_p1_shape (D : Defaults otSessionCfg) :
    matchesShape (V := Unit) (projProto D party1 dualModeOTSession)
      expectedDualModeP1Session = true := by
  unfold dualModeOTSession expectedDualModeP1Session
  rw [projProto_sendRecv_receiver D party0 party1 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Two-party blind-evaluation family (OPRF, Privacy Pass, coin toss)

Over `twoPartyCfg`. Each is a two-flight `p0 → p1 → p0` exchange (request then
response): `p0` runs `send · recv · done`, `p1` runs `recv · send · done`. -/

/-- Expected `p0` (requester) pattern: send request to `p1`, receive response, done. -/
def expectedTwoPartyP0Session : List (SessionShape (Party' twoPartyCfg)) :=
  [SessionShape.send p1, SessionShape.recv p1, SessionShape.done]

/-- Expected `p1` (responder) pattern: receive request from `p0`, send response, done. -/
def expectedTwoPartyP1Session : List (SessionShape (Party' twoPartyCfg)) :=
  [SessionShape.recv p0, SessionShape.send p0, SessionShape.done]

/-- **Right protocol — OPRF client.** `send blinded → recv evaluated → done`. -/
theorem oprf_client_shape (D : Defaults twoPartyCfg) :
    matchesShape (V := Unit) (projProto D p0 oprfSession)
      expectedTwoPartyP0Session = true := by
  unfold oprfSession expectedTwoPartyP0Session
  rw [projProto_sendRecv_sender D p0 p1 (by decide)]
  rw [projProto_sendRecv_receiver D p1 p0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — OPRF server.** `recv blinded → send evaluated → done`. -/
theorem oprf_server_shape (D : Defaults twoPartyCfg) :
    matchesShape (V := Unit) (projProto D p1 oprfSession)
      expectedTwoPartyP1Session = true := by
  unfold oprfSession expectedTwoPartyP1Session
  rw [projProto_sendRecv_receiver D p0 p1 (by decide)]
  rw [projProto_sendRecv_sender D p1 p0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — Privacy Pass client.** `send request → recv signed token → done`. -/
theorem privacyPass_client_shape (D : Defaults twoPartyCfg) :
    matchesShape (V := Unit) (projProto D p0 privacyPassSession)
      expectedTwoPartyP0Session = true := by
  unfold privacyPassSession expectedTwoPartyP0Session
  rw [projProto_sendRecv_sender D p0 p1 (by decide)]
  rw [projProto_sendRecv_receiver D p1 p0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — coin toss `p0`.** `send commitment → recv opening → done`. -/
theorem coinToss_p0_shape (D : Defaults twoPartyCfg) :
    matchesShape (V := Unit) (projProto D p0 coinTossSession)
      expectedTwoPartyP0Session = true := by
  unfold coinTossSession expectedTwoPartyP0Session
  rw [projProto_sendRecv_sender D p0 p1 (by decide)]
  rw [projProto_sendRecv_receiver D p1 p0 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## OPAQUE login (aPAKE) — accepting-path communication shape

OPAQUE login is a three-flight `client → server → client` exchange: KE1
(credential request), KE2 (credential response), KE3 (client finished). The
**communication** shape of the accepting path is therefore linear — `send · recv
· send · done` for the client, `recv · send · recv · done` for the server —
identical in structure to EDHOC. The MAC-failure **branch** (`finish_login →
None`, no KE3) is a *local* terminal decision, captured in the Rust
`typestate_fsm` `LoginOutcome` sum, not in the message pattern; so the session
model validates the accepting flow and the Rust type carries the branch. -/

/-- Session model of OPAQUE login (accepting path): client→server KE1,
server→client KE2, client→server KE3. -/
def opaqueSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 ()
    (sendRecv p2_1 p2_0 ()
      (sendRecv p2_0 p2_1 () (.ret ())))

/-- **Right protocol — OPAQUE client.** `send KE1 → recv KE2 → send KE3 → done`. -/
theorem opaque_client_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 opaqueSession)
      expectedEdhocInitiator = true := by
  unfold opaqueSession expectedEdhocInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — OPAQUE server.** `recv KE1 → send KE2 → recv KE3 → done`. -/
theorem opaque_server_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 opaqueSession)
      expectedEdhocResponder = true := by
  unfold opaqueSession expectedEdhocResponder
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## TLS 1.3 and X3DH / PQXDH (the template protocols' session models)

TLS 1.3 client handshake is three-flight (ClientHello, ServerHello, Finished):
client `send · recv · send · done`. X3DH and PQXDH initiators are *receive-first*
two-flight: the initiator receives the pre-key bundle, then sends the initial
message, so the initiator's shape is `recv · send · done`. These are the Lean
mirrors of the `tls13-hax`, `x3dh-hax`, and `pqxdh-hax` typestate FSMs. -/

/-- Session model of the TLS 1.3 handshake: client→server (ClientHello),
server→client (ServerHello), client→server (Finished). -/
def tls13Session : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ())))

/-- **Right protocol — TLS 1.3 client.** `send ClientHello → recv ServerHello → send Finished → done`. -/
theorem tls13_client_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 tls13Session)
      expectedEdhocInitiator = true := by
  unfold tls13Session expectedEdhocInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- Expected receive-first initiator pattern (X3DH/PQXDH): receive the bundle
from the responder, send the initial message, done. -/
def expectedRecvFirstInitiator : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.recv p2_1, SessionShape.send p2_1, SessionShape.done]

/-- Session model of X3DH: responder→initiator (pre-key bundle), then
initiator→responder (initial message). -/
def x3dhSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ()))

/-- **Right protocol — X3DH initiator.** `recv bundle → send init → done`. -/
theorem x3dh_initiator_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 x3dhSession)
      expectedRecvFirstInitiator = true := by
  unfold x3dhSession expectedRecvFirstInitiator
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- Session model of PQXDH (post-quantum X3DH): same receive-first two-flight as
X3DH. -/
def pqxdhSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ()))

/-- **Right protocol — PQXDH initiator.** `recv bundle → send init → done`. -/
theorem pqxdh_initiator_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 pqxdhSession)
      expectedRecvFirstInitiator = true := by
  unfold pqxdhSession expectedRecvFirstInitiator
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## More linear handshakes (OEKE 2-flight; SRP, KEMTLS 3-flight)

OEKE is a two-flight client/server handshake (`send · recv · done` client). SRP
(RFC 5054 login) and KEMTLS are three-flight (`send · recv · send · done`
client), the same structure as EDHOC. -/

/-- Session model of OEKE: client→server, server→client. -/
def oekeSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- **Right protocol — OEKE client.** `send · recv · done`. -/
theorem oeke_client_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 oekeSession)
      expectedTwoFlightInitiator = true := by
  unfold oekeSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- Session model of SRP login: client→server (hello), server→client
(challenge), client→server (proof). -/
def srpSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ())))

/-- **Right protocol — SRP client.** `send hello → recv challenge → send proof → done`. -/
theorem srp_client_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 srpSession)
      expectedEdhocInitiator = true := by
  unfold srpSession expectedEdhocInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- Session model of KEMTLS: client encaps, server response, client finished. -/
def kemtlsSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ())))

/-- **Right protocol — KEMTLS client.** `send encaps → recv response → send finished → done`. -/
theorem kemtls_client_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 kemtlsSession)
      expectedEdhocInitiator = true := by
  unfold kemtlsSession expectedEdhocInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Interactive Σ-protocol (Sigma): three-move commit/challenge/response

The prover sends a commitment, receives a challenge, and sends a response — a
three-flight `send · recv · send · done` from the prover, `recv · send · recv ·
done` from the verifier. This is the interactive (non-Fiat–Shamir) shape the Rust
`sigma-hax` FSM models. -/

/-- Session model of an interactive Σ-protocol: prover→verifier (commitment),
verifier→prover (challenge), prover→verifier (response). -/
def sigmaSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ())))

/-- **Right protocol — Σ prover.** `send commitment → recv challenge → send response → done`. -/
theorem sigma_prover_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 sigmaSession)
      expectedEdhocInitiator = true := by
  unfold sigmaSession expectedEdhocInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — Σ verifier.** `recv commitment → send challenge → recv response → done`. -/
theorem sigma_verifier_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 sigmaSession)
      expectedEdhocResponder = true := by
  unfold sigmaSession expectedEdhocResponder
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Two-party blind exchanges (PSI, Chaum blind signature)

Both are two-flight `p0 → p1 → p0` request/response exchanges over `twoPartyCfg`:
PSI (client encodes / server responds / client intersects) and Chaum
(user blinds / signer signs / user unblinds). -/

/-- Session model of PSI: client→server (blinded set), server→client (responses). -/
def psiSession : ChoreoProg twoPartyCfg Unit :=
  sendRecv p0 p1 () (sendRecv p1 p0 () (.ret ()))

/-- **Right protocol — PSI client.** `send blinded set → recv responses → done`. -/
theorem psi_client_shape (D : Defaults twoPartyCfg) :
    matchesShape (V := Unit) (projProto D p0 psiSession)
      expectedTwoPartyP0Session = true := by
  unfold psiSession expectedTwoPartyP0Session
  rw [projProto_sendRecv_sender D p0 p1 (by decide)]
  rw [projProto_sendRecv_receiver D p1 p0 (by decide)]
  simp only [projProto_ret]; rfl

/-- Session model of Chaum blind signature: user→signer (blinded), signer→user
(blind signature). -/
def chaumSession : ChoreoProg twoPartyCfg Unit :=
  sendRecv p0 p1 () (sendRecv p1 p0 () (.ret ()))

/-- **Right protocol — Chaum user.** `send blinded → recv blind-sig → done`. -/
theorem chaum_user_shape (D : Defaults twoPartyCfg) :
    matchesShape (V := Unit) (projProto D p0 chaumSession)
      expectedTwoPartyP0Session = true := by
  unfold chaumSession expectedTwoPartyP0Session
  rw [projProto_sendRecv_sender D p0 p1 (by decide)]
  rw [projProto_sendRecv_receiver D p1 p0 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Ratchet / epoch-loop protocols (Double Ratchet, Signal SPQR, PQ3)

These are epoch loops: after establishment, each round is a two-party message
that advances the ratchet. The Rust `typestate_fsm` FSMs model the loop as a
recurring `Session` state; the *communication* of one unrolled round is a
two-party alternating exchange `p0 → p1 → p0`... — i.e. the two-flight shape,
here per round. Each session below models one message round (initiator sends,
peer replies); the loop is this shape repeated. -/

/-- One Double-Ratchet message round: sender→peer, peer→sender. -/
def doubleRatchetRoundSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- **Right protocol — Double Ratchet sender (one round).** `send · recv · done`. -/
theorem doubleRatchet_sender_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 doubleRatchetRoundSession)
      expectedTwoFlightInitiator = true := by
  unfold doubleRatchetRoundSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- One Signal-SPQR message round (post-quantum ratchet). -/
def signalSpqrRoundSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- **Right protocol — Signal SPQR sender (one round).** `send · recv · done`. -/
theorem signalSpqr_sender_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 signalSpqrRoundSession)
      expectedTwoFlightInitiator = true := by
  unfold signalSpqrRoundSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- One PQ3 message round (hybrid ECDH+ML-KEM rekey). -/
def pq3RoundSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- **Right protocol — PQ3 sender (one round).** `send · recv · done`. -/
theorem pq3_sender_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 pq3RoundSession)
      expectedTwoFlightInitiator = true := by
  unfold pq3RoundSession expectedTwoFlightInitiator
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Round-barrier communication shape (concrete 3-party broadcast)

The threshold family (FROST, threshold ECDSA, MuSig2, threshold decryption) runs
a coordinator *broadcast* per round: the coordinator sends the round message to
every other party, then collects. On a concrete 3-party configuration the
coordinator's round shape is `send · send · done` (one send per receiver) and
each receiver sees `recv · done` (a bystander to the other sends). This is the
session-model mirror of the Rust `frost-hax` round-barrier FSM: the coordinator's
`broadcast` followed by per-signer `receive_*` accumulation. -/

/-- Coordinator of a concrete 3-party broadcast (party 0). -/
def bcast3Coord : Party' (bcastCfg 3) := ⟨0, by decide⟩
/-- First receiver (party 1). -/
def bcast3R1 : Party' (bcastCfg 3) := ⟨1, by decide⟩
/-- Second receiver (party 2). -/
def bcast3R2 : Party' (bcastCfg 3) := ⟨2, by decide⟩

/-- Expected coordinator broadcast shape: one send to each of the two receivers,
done. -/
def expectedBcast3Coord : List (SessionShape (Party' (bcastCfg 3))) :=
  [SessionShape.send bcast3R1, SessionShape.send bcast3R2, SessionShape.done]

/-- Expected receiver shape: one recv from the coordinator, done (a bystander to
the coordinator's send to the other receiver). -/
def expectedBcast3Receiver : List (SessionShape (Party' (bcastCfg 3))) :=
  [SessionShape.recv bcast3Coord, SessionShape.done]

/-- The concrete 3-party broadcast expands to two matched sends from the
coordinator. -/
theorem bcast3_expand :
    bcastSession 3 bcast3Coord
      = sendRecv bcast3Coord bcast3R1 () (sendRecv bcast3Coord bcast3R2 () (.ret ())) := by
  unfold bcastSession
  have h : allOthers 3 bcast3Coord = [bcast3R1, bcast3R2] := by decide
  rw [h]; simp only [bcast_cons, bcast_nil]

/-- **Round-barrier shape — coordinator.** The coordinator's projected broadcast
session is `send r1 → send r2 → done`: one send per signer, the round-1 (or
round-2) fan-out of the threshold flow. -/
theorem bcast3_coord_shape (D : Defaults (bcastCfg 3)) :
    matchesShape (V := Unit) (projProto D bcast3Coord (bcastSession 3 bcast3Coord))
      expectedBcast3Coord = true := by
  rw [bcast3_expand, expectedBcast3Coord]
  rw [projProto_sendRecv_sender D bcast3Coord bcast3R1 (by decide)]
  rw [projProto_sendRecv_sender D bcast3Coord bcast3R2 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Round-barrier shape — receiver.** A receiver's projected broadcast session
is `recv coordinator → done`: it receives the round message and is a bystander to
the coordinator's send to the other signer. -/
theorem bcast3_receiver_shape (D : Defaults (bcastCfg 3)) :
    matchesShape (V := Unit) (projProto D bcast3R1 (bcastSession 3 bcast3Coord))
      expectedBcast3Receiver = true := by
  rw [bcast3_expand, expectedBcast3Receiver]
  rw [projProto_sendRecv_receiver D bcast3Coord bcast3R1 (by decide)]
  rw [projProto_sendRecv_bystander D bcast3Coord bcast3R2 bcast3R1 (by decide) (by decide)]
  simp only [projProto_ret]; rfl

end CatCrypt.Crypto.Choreography.Session.Examples
