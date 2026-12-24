/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Crypto.PrivacyPass.Scheme

/-!
# Privacy Pass as an Atomic Choreography

Native atomic-container version of the Privacy Pass token issuance
choreography.  This is the migration of the legacy
`BroadcastChor`-based `Choreography/PrivacyPassChor.lean` to the
atomic `ChoreoProg cfg'` infrastructure.

## Atomic version of the protocol

Privacy Pass (RFC 9576-9578, Type 1: private verification) is a
2-party VOPRF-based token issuance protocol between a client and an
issuer:

1. **Blind.**  The client locally blinds the input token with the
   client nonce via `P.blind`, producing a `BlindedToken`.
2. **Send blinded token.**  The client sends the blinded token to
   the issuer.
3. **Issuer evaluation.**  The issuer applies its OPRF key to the
   blinded token via `P.evaluate` (deterministic).
4. **Send evaluation.**  The issuer sends the evaluated blinded
   token back to the client.
5. **Unblind.**  The client unblinds via `P.unblind` to recover the
   issued token, and outputs the `(BlindedToken, Token)` pair.

The atomic migration exposes the 2-party message flow that
the legacy single-step `BroadcastChor.act` collapsed:

* The local computation `P.blind n t` is named via the local-op
  shape rather than embedded in a `BroadcastChor.act` payload;
* The blinded token and the issuer's evaluation are now two
  *directed* `send` steps rather than one global broadcast, matching
  the actual Privacy Pass wire protocol.

The legacy `Choreography/PrivacyPassChor.lean` continues to work
unchanged.  This file complements it as a demonstration of the
native atomic pattern.

## References

* `Atomic/Op.lean` — atomic ChoreoOp signature
* `Atomic/Centralised.lean` — centralised handler
* `Atomic/Morphism.lean` — chorEPP packaging
* `Atomic/RunOutput.lean` — channel-state extraction
* `PrivacyPassChor.lean` — legacy `BroadcastChor` version
* RFC 9576 — The Privacy Pass Architecture
* RFC 9578 — Privacy Pass Issuance Protocols (Type 1)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.PrivacyPassChorAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Crypto.PrivacyPass.Scheme
open CatCrypt.Crypto.PrivacyPass
open scoped ENNReal

variable (P : PrivacyPassParams)

/-! ## Section 1: Local-effect signature for Privacy Pass

We expose a single named local capability per party: "blind a token
with a nonce".  The shape is `P.Nonce × P.Token` and the response is
a `P.BlindedToken`.  Only the client invokes this in the
choreography, but giving every party the same uniform local
signature mirrors the OPRF / MuSig2 pattern. -/

/-- Local-effect signature for Privacy Pass: the `blind` operation
    takes a `(nonce, token)` pair and returns a `BlindedToken`. -/
def ppLocalSig : Container where
  Shape := P.Nonce × P.Token
  Pos   := fun _ => P.BlindedToken

/-! ## Section 2: Atomic configuration

Two parties (client = 0, issuer = 1).  The wire-message type carries
`P.BlindedToken` since both directed messages — the client→issuer
blinded token and the issuer→client evaluated token — are blinded
tokens. -/

/-- Two-party atomic configuration for Privacy Pass: client and
    issuer exchanging `BlindedToken` messages, each with the
    `ppLocalSig` local signature. -/
@[reducible] def cfgAtomic : ChoreoConfig' where
  numParties := 2
  Msg        := P.BlindedToken
  LocalSig   := fun _ => ppLocalSig P

/-- The client (party 0) — blinds the input and unblinds the
    issuer's response. -/
def client : Party' (cfgAtomic P) := ⟨0, by show 0 < 2; omega⟩

/-- The issuer (party 1) — evaluates the OPRF key on the blinded
    token. -/
def issuer : Party' (cfgAtomic P) := ⟨1, by show 1 < 2; omega⟩

/-! ## Section 3: The atomic choreography

The full Privacy Pass issuance flow.  The client locally blinds the
`(nonce, token)` input and sends the blinded token to the issuer;
the issuer receives the blinded token, applies the OPRF key (a
deterministic function), and sends the evaluation back; the client
receives, unblinds, and returns the `(blindedToken, issuedToken)`
pair. -/

/-- Privacy Pass issuance as an atomic choreography parameterised by
    the issuer's key `k` and the client's `(nonce, token)` input.
    The output is the `(BlindedToken, Token)` pair: the blinded
    token (visible to the issuer) and the unblinded issued token. -/
noncomputable def chorAtomic (k : P.Key) (input : P.Nonce × P.Token) :
    ChoreoProg (cfgAtomic P) (P.BlindedToken × P.Token) :=
  let n := input.fst
  let t := input.snd
  -- Client locally blinds the (nonce, token) input.
  Container.FreeM.bind (localOp (client P) (n, t)) fun blindedToken =>
  -- Client sends the blinded token to the issuer.
  Container.FreeM.bind (send (client P) (issuer P) blindedToken) fun _ =>
  -- Issuer receives the blinded token.
  Container.FreeM.bind (receive (client P) (issuer P)) fun bt =>
  -- Issuer applies the OPRF key (deterministic) and sends back.
  let issuerResp := P.evaluate k bt
  Container.FreeM.bind (send (issuer P) (client P) issuerResp) fun _ =>
  -- Client receives the evaluation and unblinds.
  Container.FreeM.bind (receive (issuer P) (client P)) fun resp =>
  Container.FreeM.ret (blindedToken, P.unblind n resp)

/-! ## Section 4: Defaults and global handler

The defaults supply placeholders for non-active parties.  The global
handler implements every party's `blind` local op via `P.blind`. -/

/-- Default placeholder bundle for atomic Privacy Pass.  The default
    message is an arbitrary blinded token (built by blinding a
    default `(nonce, token)` pair); the default local response is
    likewise an arbitrary blinded token.

    Because the protocol is well-projected (every `localOp p` is
    only consumed in `p`'s continuation, every directed `send` is
    consumed only by its addressed `receive`), correctness theorems
    about this choreography do not depend on the particular
    placeholder values. -/
noncomputable def defaults : Defaults (cfgAtomic P) where
  msg        := P.blind default default
  local_resp := fun _ _ => P.blind default default

/-- Global per-party local handler for atomic Privacy Pass: every
    party's `blind` shape executes via `P.blind`, lifted into
    `SPComp` as a pure value. -/
noncomputable def globalH :
    ∀ q : Party' (cfgAtomic P),
      ∀ o : ((cfgAtomic P).LocalSig q).Shape,
        SPComp (((cfgAtomic P).LocalSig q).Pos o) :=
  fun _ o => SPComp.pure (P.blind o.fst o.snd)

/-! ## Section 5: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp (P.BlindedToken × P.Token)`, the type of the issuance run
`PrivacyPass.Scheme.pp_game_real`. -/

/-- Centralised execution of the atomic Privacy Pass choreography. -/
noncomputable def realAtomic
    (k : P.Key) (input : P.Nonce × P.Token) :
    SPComp (P.BlindedToken × P.Token) :=
  chorEPP_runOutput (cfg := cfgAtomic P)
    (defaults P) (globalH P) (chorAtomic P k input)

end CatCrypt.Crypto.Choreography.PrivacyPassChorAtomic
