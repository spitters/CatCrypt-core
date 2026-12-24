/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.ProjectionConsistency

/-!
# The secure-channel / key-exchange family as synchronous session models

This file internalises the message flow of six two- and three-party
secure-channel / authenticated-key-exchange handshakes as **synchronous
session-type models** on the matched fragment of
`Session/ProjectionConsistency.lean`, and proves each one realisable /
deadlock-free. The six handshakes are:

* **Noise IK** (`NoiseIKChorAtomic.lean`) — a two-message one-way authenticated
  handshake: initiator→responder (`e, es, s, ss`), then responder→initiator
  (`e, ee, se`).
* **EDHOC** (RFC 9528 Method 3, `EDHOCChorAtomic.lean`) — a three-flight
  authenticated key exchange: initiator→responder `g_x`, responder→initiator
  `(g_y, ct_3)`, initiator→responder `ct_4`.
* **WireGuard** (`WireGuardChorAtomic.lean`) — a 1.5-round Noise IKpsk2
  handshake: initiator→responder `(e_I, encStatic, encTimestamp)`, then
  responder→initiator `(e_R, encEmpty)`.
* **SSH transport** (RFC 4253, `SSHChorAtomic.lean`) — a two-flight Diffie–Hellman
  key exchange: client→server `c_pub`, then server→client `s_pub`.
* **Kerberos V** (`KerberosChorAtomic.lean`) — a three-party authentication
  flow: client→KDC (AS-REQ), KDC→client (AS-REP), client→service (AP-REQ).
* **CPace** (ASIACRYPT 2021, `CPaceChorAtomic.lean`) — a balanced-PAKE two-message
  exchange: initiator→responder `g_x`, then responder→initiator `g_y`.

For each handshake we give a session-model choreography over a shared trivial
configuration (`handshakeCfg2` for the two-party handshakes, `handshakeCfg3` for
three-party Kerberos), capturing exactly the protocol's *message flow* as a
sequence of matched `sendRecv` exchanges in the real directions, prove it
`Linear`, and derive realisability (`projFamily_linear_reaches`): the projected
family reaches an `AllDone` assignment via synchronous `GStep`s, so each session
is a deadlock-free, realisable session.

## Scope

These are **synchronous** session-type models of each handshake's *message flow*
(the matched send/receive exchanges), giving deadlock-freedom / realisability at
the session level. The local computation each `*ChorAtomic` interleaves between
exchanges (sampling DH/ephemeral keypairs, running the HKDF chains, AEAD
encryptions, MACs) is transparent to the session view, so it is omitted here:
only the number and direction of the wire exchanges are modelled, over the
trivial message type. Relating a model to the exact `*ChorAtomic` — which uses
the atomic `localOp`/`send`/`receive` operations and may decouple a `send` from
its matching `receive` — is a synchronous abstraction, not a claim of
definitional equality.

## References

* Kobeissi, Nicolas, Bhargavan. *Noise Explorer.* IEEE S&P 2019.
* RFC 9528 — EDHOC.
* Lipp, Blanchet, Bhargavan. *A Mechanised Cryptographic Proof of the WireGuard
  Virtual Private Network Protocol.* EuroS&P 2019.
* RFC 4253 — SSH Transport Layer Protocol.
* Blanchet, Jaggard, Scedrov, Tsay. *Kerberos Computational Soundness.*
  ASIACCS 2008.
* Abdalla, Haase, Hesse. *CPace.* ASIACRYPT 2021.
* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

/-! ## The trivial session configurations

Since the session view abstracts away message content and local computation, we
model every two-party handshake over one configuration `handshakeCfg2` (two
parties, a trivial `Unit` wire type, trivial per-party local signature) and the
one three-party handshake (Kerberos) over `handshakeCfg3`; the per-party local
signature is `trivialLocalSig` from `Session/Projection.lean`. -/

/-- The trivial two-party session configuration used by the two-party
handshakes: initiator/client = party `0`, responder/server = party `1`, trivial
messages, trivial locals. -/
abbrev handshakeCfg2 : ChoreoConfig' where
  numParties := 2
  Msg := Unit
  LocalSig := fun _ => trivialLocalSig

/-- The trivial three-party session configuration used by Kerberos: client =
party `0`, KDC = party `1`, service = party `2`. -/
abbrev handshakeCfg3 : ChoreoConfig' where
  numParties := 3
  Msg := Unit
  LocalSig := fun _ => trivialLocalSig

/-- Party `0` of the two-party configuration (initiator / client). -/
abbrev p2_0 : Party' handshakeCfg2 := 0

/-- Party `1` of the two-party configuration (responder / server). -/
abbrev p2_1 : Party' handshakeCfg2 := 1

/-- Kerberos client — party `0` of the three-party configuration. -/
abbrev kerbClient : Party' handshakeCfg3 := 0

/-- Kerberos KDC — party `1` of the three-party configuration. -/
abbrev kerbKDC : Party' handshakeCfg3 := 1

/-- Kerberos service — party `2` of the three-party configuration. -/
abbrev kerbService : Party' handshakeCfg3 := 2

/-! ## Noise IK

Flow (`NoiseIKChorAtomic.lean`): the initiator (party `0`) sends message 1
(`e, es, s, ss`) to the responder (party `1`); the responder then sends message 2
(`e, ee, se`) back. Two matched exchanges. -/

/-- Session model of Noise IK: initiator→responder message 1, then
responder→initiator message 2. -/
def noiseIKSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- The Noise IK session is `Linear`. -/
theorem noiseIK_session_linear : Linear noiseIKSession :=
  .step p2_0 p2_1 (by decide) () _
    (.step p2_1 p2_0 (by decide) () _ (.ret ()))

/-- **Deadlock-free Noise IK.** The projected family of the Noise IK session
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem noiseIK_session_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, GStepStar (fun p => projProto D p noiseIKSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D noiseIKSession noiseIK_session_linear

/-! ## EDHOC

Flow (`EDHOCChorAtomic.lean`): three flights — initiator (party `0`) sends `g_x`
to the responder (party `1`); the responder sends `(g_y, ct_3)` back; the
initiator sends `ct_4` to the responder. Three matched exchanges. -/

/-- Session model of EDHOC: I→R `g_x`, R→I `(g_y, ct_3)`, I→R `ct_4`. -/
def edhocSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 ()
    (sendRecv p2_1 p2_0 ()
      (sendRecv p2_0 p2_1 () (.ret ())))

/-- The EDHOC session is `Linear`. -/
theorem edhoc_session_linear : Linear edhocSession :=
  .step p2_0 p2_1 (by decide) () _
    (.step p2_1 p2_0 (by decide) () _
      (.step p2_0 p2_1 (by decide) () _ (.ret ())))

/-- **Deadlock-free EDHOC.** The projected family of the EDHOC session reaches an
`AllDone` assignment via synchronous `GStep`s. -/
theorem edhoc_session_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, GStepStar (fun p => projProto D p edhocSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D edhocSession edhoc_session_linear

/-! ## WireGuard

Flow (`WireGuardChorAtomic.lean`): the initiator (party `0`) sends message 1
(`e_I, encStatic, encTimestamp`) to the responder (party `1`); the responder
sends message 2 (`e_R, encEmpty`) back. Two matched exchanges. -/

/-- Session model of WireGuard: initiator→responder message 1, then
responder→initiator message 2. -/
def wireGuardSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- The WireGuard session is `Linear`. -/
theorem wireGuard_session_linear : Linear wireGuardSession :=
  .step p2_0 p2_1 (by decide) () _
    (.step p2_1 p2_0 (by decide) () _ (.ret ()))

/-- **Deadlock-free WireGuard.** The projected family of the WireGuard session
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem wireGuard_session_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, GStepStar (fun p => projProto D p wireGuardSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D wireGuardSession wireGuard_session_linear

/-! ## SSH transport

Flow (`SSHChorAtomic.lean`): the client (party `0`) sends its DH share `c_pub` to
the server (party `1`); the server sends its DH share `s_pub` back. Two matched
exchanges. -/

/-- Session model of SSH transport: client→server `c_pub`, then server→client
`s_pub`. -/
def sshSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- The SSH session is `Linear`. -/
theorem ssh_session_linear : Linear sshSession :=
  .step p2_0 p2_1 (by decide) () _
    (.step p2_1 p2_0 (by decide) () _ (.ret ()))

/-- **Deadlock-free SSH transport.** The projected family of the SSH session
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem ssh_session_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, GStepStar (fun p => projProto D p sshSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D sshSession ssh_session_linear

/-! ## Kerberos V

Flow (`KerberosChorAtomic.lean`): a three-party flow. The client (party
`0`) sends its identity to the KDC (party `1`, AS-REQ); the KDC sends the
`(enc_ticket, auth, mac_tag)` triple back to the client (AS-REP); the client
forwards the triple to the service (party `2`, AP-REQ). Three matched exchanges
over three parties. -/

/-- Session model of Kerberos V: client→KDC (AS-REQ), KDC→client (AS-REP),
client→service (AP-REQ). -/
def kerberosSession : ChoreoProg handshakeCfg3 Unit :=
  sendRecv kerbClient kerbKDC ()
    (sendRecv kerbKDC kerbClient ()
      (sendRecv kerbClient kerbService () (.ret ())))

/-- The Kerberos session is `Linear`. -/
theorem kerberos_session_linear : Linear kerberosSession :=
  .step kerbClient kerbKDC (by decide) () _
    (.step kerbKDC kerbClient (by decide) () _
      (.step kerbClient kerbService (by decide) () _ (.ret ())))

/-- **Deadlock-free Kerberos.** The projected family of the Kerberos session
reaches an `AllDone` assignment via synchronous `GStep`s, so the three-party
Client → KDC → Client → Service flow is a realisable, deadlock-free session. -/
theorem kerberos_session_reaches (D : Defaults handshakeCfg3) :
    ∃ Γf, GStepStar (fun p => projProto D p kerberosSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D kerberosSession kerberos_session_linear

/-! ## CPace

Flow (`CPaceChorAtomic.lean`): the initiator (party `0`) sends its public share
`g_x` to the responder (party `1`); the responder sends its public share `g_y`
back. Two matched exchanges. -/

/-- Session model of CPace: initiator→responder `g_x`, then responder→initiator
`g_y`. -/
def cpaceSession : ChoreoProg handshakeCfg2 Unit :=
  sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (.ret ()))

/-- The CPace session is `Linear`. -/
theorem cpace_session_linear : Linear cpaceSession :=
  .step p2_0 p2_1 (by decide) () _
    (.step p2_1 p2_0 (by decide) () _ (.ret ()))

/-- **Deadlock-free CPace.** The projected family of the CPace session reaches an
`AllDone` assignment via synchronous `GStep`s. -/
theorem cpace_session_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, GStepStar (fun p => projProto D p cpaceSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D cpaceSession cpace_session_linear

end CatCrypt.Crypto.Choreography.Session.Examples
