/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.Crypto.Choreography.Session.Examples.SecureChannels
public import CatCryptCore.Crypto.Choreography.Session.Examples.SecureChannels
public meta import CatCryptCore.Crypto.Choreography.Session.Examples.ObliviousTransfer
public import CatCryptCore.Crypto.Choreography.Session.Examples.ObliviousTransfer

/-!
# Machine-checked "we modelled the RIGHT protocol" — communication structure

The hax connection validates that CatCrypt models the *real* protocol. That
validation splits along two axes, and this file supplies the second one:

* **Crypto values** — that the `keygen`/DH/HKDF/AEAD leaves compute the reference
  bytes — is the KAT / `native_decide` layer over the extracted primitives (e.g.
  `TLS/TestVectors.lean`). Those primitives are opaque to the session view here.
* **Communication structure** — that the projected per-party session protocols
  carry the *right message pattern* (how many messages, in which direction,
  in which order, between which counterparties) — is what this file checks.

`Session/Projection.lean` projects a choreography to one `MProto` per party;
`Examples/{SecureChannels,ObliviousTransfer}.lean` give the per-protocol session
models. Here we state, for each connected protocol, the message pattern each
party is *expected* to run, and prove the projected `MProto` matches it. Because
the projection computes, the check is a decidable `Bool`: a model with a swapped
send/recv, a wrong counterparty, or an extra/missing flight evaluates to `false`
and the corresponding `= true` theorem fails to compile.

The `MProto` `send`/`recv` continuations are payload-dependent functions, so an
exact equality would force a `funext` over message content that the session view
deliberately abstracts. `matchesShape` instead compares against a `SessionShape`
list — the head-constructor sequence with counterparties — ignoring the payload
predicate and continuation *content* while pinning constructor, direction, and
counterparty *order*. That is exactly the communication-structure claim.

## Honest scope

These theorems validate the modelled **communication structure** (message count,
direction, order, and counterparty) of each protocol's session projection against
its expected flow, machine-checked and decidable. They do **not** validate the
cryptographic values on the wire — key derivation, DH, AEAD — which are opaque
here and are checked by the KAT layer over the extracted primitives. "The right
protocol" thus factors: crypto values by KAT, communication structure by these
checks.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
* Hinrichsen, Jacobs, Krebbers. *Multris: Functional Verification of Multiparty
  Message Passing in Separation Logic.* OOPSLA 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session

universe u v

/-! ## The shape vocabulary

A `SessionShape` is the payload-erased head of an `MProto` node: `done`, or a
`send`/`recv` remembering only its counterparty. A `List (SessionShape P)` is the
expected message pattern of one party — the observable communication structure. -/

/-- The payload-erased head constructor of an `MProto` node: `done`, or a
`send`/`recv` recording only the counterparty. A protocol's expected message
pattern for one party is a `List (SessionShape P)`. -/
inductive SessionShape (P : Type u) : Type u where
  | done : SessionShape P
  | send (dst : P) : SessionShape P
  | recv (src : P) : SessionShape P
  deriving DecidableEq

variable {P : Type u} {V : Type v} [DecidableEq P] [Inhabited V]

/-- Decidable check that a local session protocol `p` matches an expected message
pattern. It compares the head constructor sequence and counterparties, descending
through each `send`/`recv` continuation on a placeholder payload (`default`) —
ignoring the payload predicate and the message-dependent continuation *content*,
pinning only constructor, direction, counterparty, and order. -/
def matchesShape : MProto P V → List (SessionShape P) → Bool
  | .done,       [SessionShape.done]           => true
  | .send t _ k, SessionShape.send t' :: rest  => (t == t') && matchesShape (k default) rest
  | .recv f _ k, SessionShape.recv f' :: rest  => (f == f') && matchesShape (k default) rest
  | _,           _                             => false

/-! ## Noise IK (two-message one-way handshake)

Expected flow (`NoiseIKChorAtomic.lean`, modelled by `noiseIKSession`): the
initiator sends message 1 to the responder, the responder sends message 2 back.
So the initiator's session is `send · recv · done` (message 1 out, message 2 in)
and the responder's is `recv · send · done`. -/

/-- Expected initiator message pattern: send message 1 to the responder, receive
message 2, done. -/
def expectedNoiseInitiatorSession : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.send p2_1, SessionShape.recv p2_1, SessionShape.done]

/-- Expected responder message pattern: receive message 1 from the initiator,
send message 2, done. -/
def expectedNoiseResponderSession : List (SessionShape (Party' handshakeCfg2)) :=
  [SessionShape.recv p2_0, SessionShape.send p2_0, SessionShape.done]

/-- **Right protocol — Noise IK initiator.** The initiator's projected session
matches `send message-1 → recv message-2 → done`: the two-message one-way
handshake, in the initiator's direction. -/
theorem noiseIK_initiator_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 noiseIKSession)
      expectedNoiseInitiatorSession = true := by
  unfold noiseIKSession expectedNoiseInitiatorSession
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — Noise IK responder.** The responder's projected session
matches `recv message-1 → send message-2 → done`. -/
theorem noiseIK_responder_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_1 noiseIKSession)
      expectedNoiseResponderSession = true := by
  unfold noiseIKSession expectedNoiseResponderSession
  rw [projProto_sendRecv_receiver D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_sender D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Simplest OT (Chou–Orlandi, two matched exchanges)

Expected flow (`SimplestOTChorAtomic.lean`, modelled by `simplestOTSession`): the
sender (party `0`) sends the DH element `A` to the receiver (party `1`); the
receiver sends `B` back. Sender session `send · recv · done`, receiver session
`recv · send · done`. -/

/-- Expected Simplest-OT sender pattern: send `A` to the receiver, receive `B`,
done. -/
def expectedSimplestOTSenderSession : List (SessionShape (Party' otSessionCfg)) :=
  [SessionShape.send party1, SessionShape.recv party1, SessionShape.done]

/-- Expected Simplest-OT receiver pattern: receive `A` from the sender, send `B`,
done. -/
def expectedSimplestOTReceiverSession : List (SessionShape (Party' otSessionCfg)) :=
  [SessionShape.recv party0, SessionShape.send party0, SessionShape.done]

/-- **Right protocol — Simplest OT sender.** The sender's projected session
matches `send A → recv B → done`. -/
theorem simplestOT_sender_shape (D : Defaults otSessionCfg) :
    matchesShape (V := Unit) (projProto D party0 simplestOTSession)
      expectedSimplestOTSenderSession = true := by
  unfold simplestOTSession expectedSimplestOTSenderSession
  rw [projProto_sendRecv_sender D party0 party1 (by decide)]
  rw [projProto_sendRecv_receiver D party1 party0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — Simplest OT receiver.** The receiver's projected session
matches `recv A → send B → done`. -/
theorem simplestOT_receiver_shape (D : Defaults otSessionCfg) :
    matchesShape (V := Unit) (projProto D party1 simplestOTSession)
      expectedSimplestOTReceiverSession = true := by
  unfold simplestOTSession expectedSimplestOTReceiverSession
  rw [projProto_sendRecv_receiver D party0 party1 (by decide)]
  rw [projProto_sendRecv_sender D party1 party0 (by decide)]
  simp only [projProto_ret]; rfl

/-! ## Kerberos V (three-party authentication flow)

Expected flow (`KerberosChorAtomic.lean`, modelled by `kerberosSession`): a
genuinely three-party pattern. The client sends the AS-REQ to the KDC; the KDC
sends the AS-REP back to the client; the client forwards the AP-REQ to the
service. Each party sees a different slice:

* client — `send KDC → recv KDC → send service → done` (all three exchanges),
* KDC — `recv client → send client → done` (blind to the AP-REQ),
* service — `recv client → done` (blind to the first two exchanges).

The bystander cases (KDC and service each skip exchanges they do not touch)
witness that the projection tracks *who talks to whom*, not just message count. -/

/-- Expected Kerberos client pattern: send AS-REQ to the KDC, receive AS-REP,
send AP-REQ to the service, done. -/
def expectedKerberosClientSession : List (SessionShape (Party' handshakeCfg3)) :=
  [SessionShape.send kerbKDC, SessionShape.recv kerbKDC, SessionShape.send kerbService,
    SessionShape.done]

/-- Expected Kerberos KDC pattern: receive AS-REQ from the client, send AS-REP,
done (the KDC does not participate in the AP-REQ). -/
def expectedKerberosKDCSession : List (SessionShape (Party' handshakeCfg3)) :=
  [SessionShape.recv kerbClient, SessionShape.send kerbClient, SessionShape.done]

/-- Expected Kerberos service pattern: receive the AP-REQ from the client, done
(the service is a bystander to the first two exchanges). -/
def expectedKerberosServiceSession : List (SessionShape (Party' handshakeCfg3)) :=
  [SessionShape.recv kerbClient, SessionShape.done]

/-- **Right protocol — Kerberos client.** The client's projected session matches
the full three-flight `send KDC → recv KDC → send service → done`. -/
theorem kerberos_client_shape (D : Defaults handshakeCfg3) :
    matchesShape (V := Unit) (projProto D kerbClient kerberosSession)
      expectedKerberosClientSession = true := by
  unfold kerberosSession expectedKerberosClientSession
  rw [projProto_sendRecv_sender D kerbClient kerbKDC (by decide)]
  rw [projProto_sendRecv_receiver D kerbKDC kerbClient (by decide)]
  rw [projProto_sendRecv_sender D kerbClient kerbService (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — Kerberos KDC.** The KDC's projected session matches
`recv client → send client → done`, invisible to the client→service AP-REQ. -/
theorem kerberos_kdc_shape (D : Defaults handshakeCfg3) :
    matchesShape (V := Unit) (projProto D kerbKDC kerberosSession)
      expectedKerberosKDCSession = true := by
  unfold kerberosSession expectedKerberosKDCSession
  rw [projProto_sendRecv_receiver D kerbClient kerbKDC (by decide)]
  rw [projProto_sendRecv_sender D kerbKDC kerbClient (by decide)]
  rw [projProto_sendRecv_bystander D kerbClient kerbService kerbKDC (by decide) (by decide)]
  simp only [projProto_ret]; rfl

/-- **Right protocol — Kerberos service.** The service's projected session
matches `recv client → done`, blind to the client↔KDC exchanges. -/
theorem kerberos_service_shape (D : Defaults handshakeCfg3) :
    matchesShape (V := Unit) (projProto D kerbService kerberosSession)
      expectedKerberosServiceSession = true := by
  unfold kerberosSession expectedKerberosServiceSession
  rw [projProto_sendRecv_bystander D kerbClient kerbKDC kerbService (by decide) (by decide)]
  rw [projProto_sendRecv_bystander D kerbKDC kerbClient kerbService (by decide) (by decide)]
  rw [projProto_sendRecv_receiver D kerbClient kerbService (by decide)]
  simp only [projProto_ret]; rfl

/-! ## The checks are decidable — a wrong pattern is rejected

`matchesShape` is a `Bool`, so validating the communication structure is a
decidable computation. The following witness that a *wrong* model does not
validate: a swapped send/recv order and a wrong counterparty each evaluate to
`false`, so the analogous `= true` theorem would fail to compile. This is the
sense in which these checks catch a mis-modelled protocol flow. -/

/-- A swapped send/recv order (initiator drawn as receiving first) is **rejected**:
the projected initiator session does not match a `recv`-first pattern. -/
theorem noiseIK_wrong_order_rejected (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 noiseIKSession)
      [SessionShape.recv p2_1, SessionShape.send p2_1, SessionShape.done] = false := by
  unfold noiseIKSession
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- A wrong counterparty (initiator's first send addressed to itself) is
**rejected**. -/
theorem noiseIK_wrong_counterparty_rejected (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 noiseIKSession)
      [SessionShape.send p2_0, SessionShape.recv p2_1, SessionShape.done] = false := by
  unfold noiseIKSession
  rw [projProto_sendRecv_sender D p2_0 p2_1 (by decide)]
  rw [projProto_sendRecv_receiver D p2_1 p2_0 (by decide)]
  simp only [projProto_ret]; rfl

/-- **Remark — what these validate.** Each `*_shape` theorem is a machine-checked
statement that the projected per-party session carries the protocol's expected
message pattern (count, direction, order, counterparty). Since `matchesShape` is
decidable, a wrong send/recv order or counterparty is rejected
(`noiseIK_wrong_order_rejected`, `noiseIK_wrong_counterparty_rejected`), so the
`= true` theorems would not compile for a mis-modelled flow — validating "the
right protocol was modelled" for the communication structure. The cryptographic
values on the wire are opaque here and are validated separately by the KAT layer
over the extracted primitives. -/
theorem right_protocol_communication_structure (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 noiseIKSession)
        expectedNoiseInitiatorSession = true ∧
    matchesShape (V := Unit) (projProto D p2_1 noiseIKSession)
        expectedNoiseResponderSession = true :=
  ⟨noiseIK_initiator_shape D, noiseIK_responder_shape D⟩

end CatCrypt.Crypto.Choreography.Session.Examples
