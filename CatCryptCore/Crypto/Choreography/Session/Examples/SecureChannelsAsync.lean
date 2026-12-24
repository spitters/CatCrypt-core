/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Async
public import CatCryptCore.Crypto.Choreography.Session.Examples.SecureChannels

/-!
# The secure-channel / key-exchange family as asynchronous session models

The six secure-channel / authenticated-key-exchange handshakes internalised
synchronously in `Session/Examples/SecureChannels.lean` — Noise IK, EDHOC,
WireGuard, SSH, Kerberos V, CPace — all run in practice over an **asynchronous**
network whose delivery schedule the adversary controls: a party's `send`
deposits a payload into a per-pair FIFO channel and returns immediately, and the
counterparty consumes it from the head of that channel at some later point. The
asynchronous model of `Session/Async.lean` is therefore the honest one for these
handshakes.

This file records their **asynchronous realisability**. For each handshake we
transport its synchronous `Linear` structure (`<proto>_session_linear` in
`SecureChannels.lean`) through the synchronous→asynchronous embedding
(`gstep_to_astar` / `gstar_to_astar`, packaged as `projFamily_linear_areaches`):
the projected endpoint family, started with all channels empty, runs to
completion in the buffered model — every matched block fires as an
`asend`/`arecv` pair — and terminates in an `AAllDone` configuration with every
channel drained.

## Scope

These theorems establish asynchronous **realisability** over the buffered
per-pair channel model: the projected endpoints of each handshake run to
completion and every buffer ends empty, the model matching each protocol's real
adversarial-delivery setting. This is exactly the structure that transports for
free from the synchronous `Linear` proof through the sync→async embedding. Full
asynchronous **consistency** — the absence of any reachable deadlock under
adversarial scheduling (`AConsistent`) — is the general theorem being proved
separately; it is not claimed here.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008 —
  the per-pair FIFO channel semantics underlying the asynchronous model.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session

/-! ## Noise IK -/

/-- **Asynchronous realisability of Noise IK.** The projected endpoint family of
the Noise IK session, started with empty channels, runs to an `AAllDone`
configuration in the buffered model. -/
theorem noiseIK_async_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, AStepStar
        (⟨fun p => projProto D p noiseIKSession, emptyBuf⟩ :
          AConfig (Party' handshakeCfg2) handshakeCfg2.Msg)
        ⟨Γf, emptyBuf⟩ ∧
      AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' handshakeCfg2) handshakeCfg2.Msg) :=
  projFamily_linear_areaches D noiseIKSession noiseIK_session_linear

/-! ## EDHOC -/

/-- **Asynchronous realisability of EDHOC.** The projected endpoint family of the
EDHOC session, started with empty channels, runs to an `AAllDone` configuration
in the buffered model. -/
theorem edhoc_async_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, AStepStar
        (⟨fun p => projProto D p edhocSession, emptyBuf⟩ :
          AConfig (Party' handshakeCfg2) handshakeCfg2.Msg)
        ⟨Γf, emptyBuf⟩ ∧
      AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' handshakeCfg2) handshakeCfg2.Msg) :=
  projFamily_linear_areaches D edhocSession edhoc_session_linear

/-! ## WireGuard -/

/-- **Asynchronous realisability of WireGuard.** The projected endpoint family of
the WireGuard session, started with empty channels, runs to an `AAllDone`
configuration in the buffered model. -/
theorem wireGuard_async_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, AStepStar
        (⟨fun p => projProto D p wireGuardSession, emptyBuf⟩ :
          AConfig (Party' handshakeCfg2) handshakeCfg2.Msg)
        ⟨Γf, emptyBuf⟩ ∧
      AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' handshakeCfg2) handshakeCfg2.Msg) :=
  projFamily_linear_areaches D wireGuardSession wireGuard_session_linear

/-! ## SSH transport -/

/-- **Asynchronous realisability of SSH transport.** The projected endpoint
family of the SSH session, started with empty channels, runs to an `AAllDone`
configuration in the buffered model. -/
theorem ssh_async_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, AStepStar
        (⟨fun p => projProto D p sshSession, emptyBuf⟩ :
          AConfig (Party' handshakeCfg2) handshakeCfg2.Msg)
        ⟨Γf, emptyBuf⟩ ∧
      AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' handshakeCfg2) handshakeCfg2.Msg) :=
  projFamily_linear_areaches D sshSession ssh_session_linear

/-! ## Kerberos V -/

/-- **Asynchronous realisability of Kerberos V.** The projected endpoint family
of the three-party Kerberos session (Client → KDC → Client → Service), started
with empty channels, runs to an `AAllDone` configuration in the buffered model. -/
theorem kerberos_async_reaches (D : Defaults handshakeCfg3) :
    ∃ Γf, AStepStar
        (⟨fun p => projProto D p kerberosSession, emptyBuf⟩ :
          AConfig (Party' handshakeCfg3) handshakeCfg3.Msg)
        ⟨Γf, emptyBuf⟩ ∧
      AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' handshakeCfg3) handshakeCfg3.Msg) :=
  projFamily_linear_areaches D kerberosSession kerberos_session_linear

/-! ## CPace -/

/-- **Asynchronous realisability of CPace.** The projected endpoint family of the
CPace session, started with empty channels, runs to an `AAllDone` configuration
in the buffered model. -/
theorem cpace_async_reaches (D : Defaults handshakeCfg2) :
    ∃ Γf, AStepStar
        (⟨fun p => projProto D p cpaceSession, emptyBuf⟩ :
          AConfig (Party' handshakeCfg2) handshakeCfg2.Msg)
        ⟨Γf, emptyBuf⟩ ∧
      AAllDone (⟨Γf, emptyBuf⟩ : AConfig (Party' handshakeCfg2) handshakeCfg2.Msg) :=
  projFamily_linear_areaches D cpaceSession cpace_session_linear

end CatCrypt.Crypto.Choreography.Session.Examples
