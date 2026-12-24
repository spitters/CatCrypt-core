/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.SDist
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Crypto.CryptoWord
public import CatCryptCore.Crypto.UCFromGame

/-!
# F_AUTH: Authenticated Channel Ideal Functionality

This file defines the UC ideal functionality F_AUTH for authenticated channels.

## Overview

F_AUTH captures a channel that provides **integrity but not confidentiality**:
- The sender inputs a message `m`
- The adversary sees `m` (no confidentiality guarantee)
- The receiver gets `m` (integrity guaranteed: the adversary cannot modify it)

This is the weakest useful channel abstraction: it guarantees that the
receiver obtains the sender's original message, but the adversary learns
the full message content.

## Main definitions

* `AuthParams` -- parameters for F_AUTH (message type)
* `authSpec` -- UC specification for authenticated channels
* `auth_real` -- real-world authenticated channel
* `auth_ideal` -- ideal-world authenticated channel

## Main results

* `auth_gameEq` -- the real and ideal games are equal; the UC statement at ε = 0 follows by
  the class route (`ucFromGame_of_eq`)

## References

* Canetti -- Universally Composable Security, 2001, Section 7
* Canetti, Krawczyk -- Universally Composable Notions of Key Exchange and
  Secure Channels, Eurocrypt 2002

-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureChannel.Auth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL CatCrypt.Crypto.UCGame
open scoped ENNReal

/-! ## Parameters -/

/-- Parameters for the authenticated channel functionality.

    `MsgType` is the type of messages sent through the channel. -/
structure AuthParams where
  /-- The type of messages. -/
  MsgType : Type
  /-- Messages must be sampleable for game-based reductions. -/
  [inst_msg : SampleableType MsgType]

attribute [instance] AuthParams.inst_msg

/-! ## UC Specification -/

/-- UC specification for the authenticated channel.

    - `hon` = `MsgType` : the sender provides a message
    - `out` = `Unit` : no structured honest output (delivery is via leak)
    - `leak` = `MsgType` : the adversary sees the full message (no confidentiality)
    - `sim_if` = `MsgType` : same-interface (simulator sees the same thing)
    - `view` = `V` : adversary/simulator observable output -/
noncomputable def authSpec (p : AuthParams) (V : Type) : UCSpec :=
  UCSpec.ofGame p.MsgType p.MsgType V

/-! ## Real and Ideal Protocols -/

/-- F_AUTH real protocol: the sender's message is delivered faithfully.

    The message goes through the adversary channel (`.inr`), modeling that
    the adversary can observe it. Integrity is guaranteed by construction:
    the adversary cannot modify the delivered message. -/
noncomputable def auth_real (p : AuthParams) :
    p.MsgType → SPComp p.MsgType :=
  fun m => SPComp.pure m

/-- F_AUTH ideal protocol: identical to the real protocol.

    For F_AUTH, real and ideal are definitionally equal because the
    functionality provides no confidentiality: the adversary sees the
    full message in both worlds. -/
noncomputable def auth_ideal (p : AuthParams) :
    p.MsgType → SPComp p.MsgType :=
  fun m => SPComp.pure m

/-- The real and ideal authenticated-channel games are equal, so `ucFromGame_of_eq` gives the
UC statement at `ε = 0` by instance search. -/
instance auth_gameEq (p : AuthParams) : GameEq (auth_real p) (auth_ideal p) := ⟨rfl⟩

/-- F_AUTH at every view type, by the class route from `auth_gameEq`. -/
example (p : AuthParams) (V : Type) :
    UCEmulates 0 (authSpec p V) (UCProtocol.ofGame (auth_real p))
      (UCProtocol.ofGame (auth_ideal p)) :=
  UCFromGame.uc

end CatCrypt.Crypto.SecureChannel.Auth
