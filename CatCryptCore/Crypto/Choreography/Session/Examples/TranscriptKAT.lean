/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Examples.ProtocolValidation

/-!
# Transcript-KAT: session projection against the RFC message flow

`ProtocolValidation.lean` checks each party's projected session type against a
hand-written expected shape. This file supplies the missing source of truth: a
single **global transcript** — the RFC-specified sequence of `(sender, receiver)`
messages — from which every party's expected shape is *derived*. Checking the
projection against the transcript-derived shapes is the structural half of a
transcript known-answer test: it validates that the modelled protocol has the
right message flow, with one cited transcript rather than independent per-party
patterns.

* `GlobalTranscript P` is the message sequence; `expectedShapeOf` projects it to a
  party's per-party `SessionShape` list.
* `noiseIK_realizes_transcript` proves the Noise IK projection realizes its
  transcript at every party.
* `tls13_transcript` / `mls_epoch_transcript` record the RFC 8446 / RFC 9420
  message flows; `transcriptWellFormed` is a decidable sanity check.

## The two halves of a transcript-KAT

This module is the **structural** half (Lean, decidable, light — no kernel
evaluation of crypto). The **byte-level** half runs on the Rust side: the
reference implementation's actual message trace is checked against the official
transcript vectors (RFC 8448 for TLS, the `mls-implementations` JSON vectors for
MLS). Together they validate that the message flow the framework models is the
RFC's — the structural check on the projected types, the byte check on the wire.

The transcript-KAT is also what underwrites a ghost-annotated extraction: a
`ghost(kind = "send")` sequence is trustworthy only if it matches the real
message trace, and that is exactly what the byte-level half validates while this
half fixes the intended flow.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic

universe u
variable {P : Type u}

/-- A global transcript: the protocol's RFC-specified sequence of
`(sender, receiver)` messages — one cited source of truth for the whole
protocol's message flow. -/
abbrev GlobalTranscript (P : Type u) : Type u := List (P × P)

/-- Project a global transcript to one party `p`'s expected per-party session
shape: each message `(s, r)` contributes `send r` at the sender, `recv s` at the
receiver, and nothing elsewhere; the sequence ends in `done`. -/
def expectedShapeOf [DecidableEq P] (t : GlobalTranscript P) (p : P) :
    List (SessionShape P) :=
  (t.filterMap (fun sr =>
      if p = sr.1 then some (SessionShape.send sr.2)
      else if p = sr.2 then some (SessionShape.recv sr.1)
      else none)) ++ [SessionShape.done]

/-- A transcript is well-formed when no message is self-addressed. -/
def transcriptWellFormed [DecidableEq P] (t : GlobalTranscript P) : Bool :=
  t.all (fun sr => sr.1 != sr.2)

/-! ## Noise IK -/

/-- **Noise IK transcript** (Noise spec / the `NoiseIKChorAtomic` flow): message 1
initiator→responder, message 2 responder→initiator. -/
def noiseIK_transcript : GlobalTranscript (Party' handshakeCfg2) :=
  [(p2_0, p2_1), (p2_1, p2_0)]

/-- **Transcript-KAT (Noise IK).** The projected session types of the Noise IK
choreography realize the single Noise-spec message transcript: at every party the
projection matches the transcript's per-party shape. One cited transcript, not
per-party hand-written patterns. -/
theorem noiseIK_realizes_transcript (D : Defaults handshakeCfg2) :
    matchesShape (V := Unit) (projProto D p2_0 noiseIKSession)
        (expectedShapeOf noiseIK_transcript p2_0) = true
    ∧ matchesShape (V := Unit) (projProto D p2_1 noiseIKSession)
        (expectedShapeOf noiseIK_transcript p2_1) = true := by
  refine ⟨?_, ?_⟩
  · rw [show expectedShapeOf noiseIK_transcript p2_0
          = expectedNoiseInitiatorSession from by decide]
    exact noiseIK_initiator_shape D
  · rw [show expectedShapeOf noiseIK_transcript p2_1
          = expectedNoiseResponderSession from by decide]
    exact noiseIK_responder_shape D

/-- The Noise IK transcript has no self-addressed message. -/
theorem noiseIK_transcript_wf : transcriptWellFormed noiseIK_transcript = true := by decide

/-- A self-addressed transcript is rejected — the well-formedness check has teeth. -/
theorem selfSend_transcript_rejected :
    transcriptWellFormed [(p2_0, p2_0)] = false := by decide

/-! ## RFC-cited transcripts for TLS 1.3 and MLS

These record the message flows as data (client `0`, server `1`; committer `0`).
Their per-party shapes are `expectedShapeOf`-derived exactly as Noise IK's;
realizing them against session choreographies is the extension point (MLS via
`Examples/MLS.lean`). -/

/-- **TLS 1.3 transcript** (RFC 8446 §2, one-RTT): `ClientHello` (0→1); the server
flight `ServerHello`, `EncryptedExtensions`, `Certificate`, `CertificateVerify`,
`Finished` (1→0); client `Finished` (0→1). -/
def tls13_transcript : GlobalTranscript (Fin 2) :=
  [(0, 1), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 1)]

/-- The TLS 1.3 transcript has no self-addressed message. -/
theorem tls13_transcript_wf : transcriptWellFormed tls13_transcript = true := by decide

/-- **MLS single-epoch commit transcript** (RFC 9420): committer `0` disseminates
the commit to each other group member (here a 3-member group: `0→1`, `0→2`). -/
def mls_epoch_transcript : GlobalTranscript (Fin 3) := [(0, 1), (0, 2)]

/-- The MLS epoch commit transcript has no self-addressed message. -/
theorem mls_epoch_transcript_wf : transcriptWellFormed mls_epoch_transcript = true := by decide

end CatCrypt.Crypto.Choreography.Session.Examples
