/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Examples.ProtocolValidation

/-!
# The typestate ↔ projProto identity (full `MProto` equality)

The `matchesShape` theorems in `ProtocolValidation{,Extended}.lean` validate the
*skeleton* of a party's projected session: the head-constructor sequence (send /
recv / done) with counterparties. `matchesShape` deliberately erases two things —
the payload predicate `Φ` and the continuation *as a function* (it descends each
continuation only on the placeholder `default`).

This file states and proves the stronger identity: the session a party's Rust
`typestate_fsm` FSM realizes is *equal, as an `MProto`* (predicates and
continuation functions included), to the endpoint projection `projProto D p
session`. This is the mechanized form of "extracted_session = projProto D p
session".

## The FSM side, independently of the choreography

A party's typestate FSM performs an ordered sequence of communication actions —
the ghost `send`/`recv` calls its transitions make. We record that sequence as a
`List (FsmStep P)` (the FSM's *own* structure, read off its transitions, not off
the choreography) and fold it into the session it realizes via `fsmSession`. The
identity theorems below prove `fsmSession (fsmSteps p) = projProto D p session`
for each party — two independently-authored objects (the FSM step-list, the
choreography) that compute the same `MProto`.

The session configurations use `Msg := Unit`, so a send node demands payload `()`
and a recv accepts anything, matching `projProto`'s `Φ`s. The equality is thus an
`MProto` equality; `matchesShape_fsmSession` recovers the `matchesShape` skeleton
from it.

## Scope

`fsmSteps p` is a Lean transcription of the Rust FSM's transition sequence, taken
from `<crate>-hax/src/typestate_fsm.rs`. Proving that this step-list is what
`cargo hax into lean` produces from the Rust FSM is left open. The theorems here
state the `MProto` equality given the step-list.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session

universe u

/-- One communication action of a party's typestate FSM: a `send` transition to
`dst`, or a `recv` transition from `src`. The ordered list of these is the FSM's
observable structure, read off its transitions. -/
inductive FsmStep (P : Type u) where
  | send (dst : P)
  | recv (src : P)

/-- The session (`MProto`) a party's FSM realizes, folded from its ordered
communication steps. The payload predicates match `projProto`'s, which are
trivial over the `Unit`-message session configurations (`send`/`recv` accept any
payload); the identity therefore holds by `MProto` equality, continuation
functions included. -/
def fsmSession {P : Type u} : List (FsmStep P) → MProto P Unit
  | [] => .done
  | .send d :: rest => .send d (fun _ => True) (fun _ => fsmSession rest)
  | .recv s :: rest => .recv s (fun _ => True) (fun _ => fsmSession rest)

/-- The payload-erased shape of an FSM step-list (for the `matchesShape` bridge). -/
def shapeOf {P : Type u} : List (FsmStep P) → List (SessionShape P)
  | [] => [SessionShape.done]
  | .send d :: rest => SessionShape.send d :: shapeOf rest
  | .recv s :: rest => SessionShape.recv s :: shapeOf rest

/-- **The identity implies the skeleton.** The session an FSM step-list folds to
matches its own payload-erased shape — so once `fsmSession (fsmSteps p) =
projProto D p session` is proved, the corresponding `matchesShape` theorem
follows. The full `MProto` equality is therefore strictly stronger than the
shape check. -/
theorem matchesShape_fsmSession {P : Type u} [DecidableEq P]
    (steps : List (FsmStep P)) :
    matchesShape (V := Unit) (fsmSession steps) (shapeOf steps) = true := by
  induction steps with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | send d => simp only [fsmSession, shapeOf, matchesShape, beq_self_eq_true, Bool.true_and]; exact ih
    | recv s => simp only [fsmSession, shapeOf, matchesShape, beq_self_eq_true, Bool.true_and]; exact ih

/-! ## Generic identities for the two- and three-flight matched fragments

A matched two-flight handshake `s → r → s` projects, at the initiator `s`, to
exactly `fsmSession [send r, recv r]`; three-flight `s → r → s` at `s` to
`fsmSession [send r, recv r, send r]`. These generic lemmas discharge the
identity for every protocol in the corresponding class at once. -/

/-- **Two-flight identity — initiator.** For any matched two-flight handshake
`s → r → s`, the initiator's FSM session `[send r, recv r]` equals `projProto`
of the choreography at `s`. Full `MProto` equality. -/
theorem fsmSession_eq_projProto_twoFlight_sender
    (D : Defaults handshakeCfg2) (s r : Party' handshakeCfg2) (hsr : s ≠ r) :
    fsmSession [FsmStep.send r, FsmStep.recv r]
      = projProto D s (sendRecv s r () (sendRecv r s () (.ret ()))) := by
  rw [projProto_sendRecv_sender D s r hsr,
      projProto_sendRecv_receiver D r s (Ne.symm hsr)]
  simp only [projProto_ret]
  rfl

/-- **Two-flight identity — responder.** The responder `r`'s FSM session
`[recv s, send s]` equals `projProto` at `r`. -/
theorem fsmSession_eq_projProto_twoFlight_receiver
    (D : Defaults handshakeCfg2) (s r : Party' handshakeCfg2) (hsr : s ≠ r) :
    fsmSession [FsmStep.recv s, FsmStep.send s]
      = projProto D r (sendRecv s r () (sendRecv r s () (.ret ()))) := by
  rw [projProto_sendRecv_receiver D s r hsr,
      projProto_sendRecv_sender D r s (Ne.symm hsr)]
  simp only [projProto_ret]
  rfl

/-- **Three-flight identity — initiator.** For a matched three-flight `s → r → s`
handshake, the initiator's FSM session `[send r, recv r, send r]` equals
`projProto` at `s`. -/
theorem fsmSession_eq_projProto_threeFlight_sender
    (D : Defaults handshakeCfg2) (s r : Party' handshakeCfg2) (hsr : s ≠ r) :
    fsmSession [FsmStep.send r, FsmStep.recv r, FsmStep.send r]
      = projProto D s (sendRecv s r () (sendRecv r s () (sendRecv s r () (.ret ())))) := by
  rw [projProto_sendRecv_sender D s r hsr,
      projProto_sendRecv_receiver D r s (Ne.symm hsr),
      projProto_sendRecv_sender D s r hsr]
  simp only [projProto_ret]
  rfl

/-! ## Named instances: the identity for concrete protocols

Each protocol's FSM step-list, read off its `typestate_fsm.rs`, folds to the same
`MProto` as its choreography projection. -/

/-- The NoiseIK initiator FSM's steps (`send_msg1` to the responder, `recv_msg2`),
read off `noise-hax`'s `typestate_fsm.rs`. -/
def noiseIKInitiatorSteps : List (FsmStep (Party' handshakeCfg2)) :=
  [FsmStep.send p2_1, FsmStep.recv p2_1]

/-- **NoiseIK initiator — extracted_session = projProto.** The session the NoiseIK
initiator's typestate FSM realizes equals the endpoint projection of
`noiseIKSession` onto the initiator, as an `MProto` (payload predicates and
continuation functions included). -/
theorem noiseIK_initiator_identity (D : Defaults handshakeCfg2) :
    fsmSession noiseIKInitiatorSteps = projProto D p2_0 noiseIKSession := by
  unfold noiseIKInitiatorSteps noiseIKSession
  exact fsmSession_eq_projProto_twoFlight_sender D p2_0 p2_1 (by decide)

/-- The NoiseIK responder FSM's steps (`recv_msg1`, `send_msg2`). -/
def noiseIKResponderSteps : List (FsmStep (Party' handshakeCfg2)) :=
  [FsmStep.recv p2_0, FsmStep.send p2_0]

/-- **NoiseIK responder — extracted_session = projProto.** -/
theorem noiseIK_responder_identity (D : Defaults handshakeCfg2) :
    fsmSession noiseIKResponderSteps = projProto D p2_1 noiseIKSession := by
  unfold noiseIKResponderSteps noiseIKSession
  exact fsmSession_eq_projProto_twoFlight_receiver D p2_0 p2_1 (by decide)

/-- The NoiseIK initiator's projected session has the FSM's shape, as a
consequence of the `MProto` equality: rewrite along the identity, then apply
`matchesShape_fsmSession`. -/
theorem noiseIK_initiator_identity_implies_shape (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 noiseIKSession)
      (shapeOf noiseIKInitiatorSteps) = true := by
  rw [← noiseIK_initiator_identity D]
  exact matchesShape_fsmSession noiseIKInitiatorSteps

/-! ## Three-flight instance (TLS 1.3 client)

The TLS 1.3 client FSM (`Init → AwaitingServerHello → Established`, with the
Finished flight) performs `send · recv · send`. -/

/-- The TLS 1.3 client FSM's steps (ClientHello, ServerHello, Finished), read off
`tls13-hax`'s `typestate_fsm.rs`. -/
def tls13ClientSteps : List (FsmStep (Party' handshakeCfg2)) :=
  [FsmStep.send p2_1, FsmStep.recv p2_1, FsmStep.send p2_1]

/-- **TLS 1.3 client — extracted_session = projProto** (three-flight). -/
theorem tls13_client_identity (D : Defaults handshakeCfg2) :
    fsmSession tls13ClientSteps
      = projProto D p2_0 (sendRecv p2_0 p2_1 () (sendRecv p2_1 p2_0 () (sendRecv p2_0 p2_1 () (.ret ())))) := by
  unfold tls13ClientSteps
  exact fsmSession_eq_projProto_threeFlight_sender D p2_0 p2_1 (by decide)

end CatCrypt.Crypto.Choreography.Session.Examples
