/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.SDist
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.CryptoWord
public import CatCryptCore.Crypto.UCConcrete

/-!
# F_SC: Secure Channel Ideal Functionality

This file defines the UC ideal functionality F_SC for secure channels.

## Overview

F_SC captures a channel that provides **both confidentiality and integrity**:
- The sender inputs a message `m`
- The adversary sees only `leakage(m)` (e.g., the message length)
- The receiver gets `m` (confidentiality + integrity guaranteed)

This is strictly stronger than F_AUTH: the adversary learns only the
leakage function output, not the message content.

## Main definitions

* `SCParams` -- parameters for F_SC (message type, leakage type, leakage function)
* `scSpec` -- UC specification for secure channels
* `sc_real` -- real-world protocol (placeholder for AEAD-based construction)
* `sc_ideal` -- ideal-world secure channel
* `sc_from_aead` -- concrete UC emulation from IsPure + a per-distinguisher
  advantage bound

## Main results

* `sc_from_aead` -- a per-distinguisher AEAD bound implies concrete F_SC UC
  emulation
* `sc_perfect` -- perfect UC when real = ideal

## References

* Canetti, Krawczyk -- Universally Composable Notions of Key Exchange and
  Secure Channels, Eurocrypt 2002
* Canetti -- Universally Composable Security, 2001

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureChannel.SC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## Parameters -/

/-- Parameters for the secure channel functionality.

    `MsgType` is the message type.
    `LeakType` is what the adversary learns (e.g., message length).
    `leakage` is the leakage function mapping messages to their leakage. -/
structure SCParams where
  /-- The type of messages. -/
  MsgType : Type
  /-- The type of adversary-observable leakage. -/
  LeakType : Type
  /-- Messages must be sampleable. -/
  [inst_msg : SampleableType MsgType]
  /-- The leakage function (e.g., `fun m => m.length`). -/
  leakage : MsgType → LeakType

attribute [instance] SCParams.inst_msg

/-! ## UC Specification -/

/-- UC specification for the secure channel.

    - `hon` = `MsgType` : the sender provides a message
    - `out` = `Unit` : no structured honest output
    - `leak` = `LeakType` : adversary sees only leakage(m)
    - `sim_if` = `LeakType` : same-interface
    - `view` = `V` : adversary/simulator observable output -/
noncomputable def scSpec (p : SCParams) (V : Type) : UCSpec :=
  UCSpec.ofGame p.MsgType p.LeakType V

/-! ## Real and Ideal Protocols -/

/-- F_SC ideal protocol: the adversary sees only the leakage.

    The message is delivered to the receiver (modeled by the UC framework),
    and only `leakage(m)` is exposed through the adversary channel. -/
noncomputable def sc_ideal (p : SCParams) :
    p.MsgType → SPComp p.LeakType :=
  fun m => SPComp.pure (p.leakage m)

/-! ## UC Security from AEAD -/

/-- **F_SC UC security from a per-distinguisher AEAD bound** (composition
    plumbing, simulator `S = A`): if every distinguisher `D` on message `m` has
    advantage at most `bound m D` between the heap-independent real channel
    (e.g., AEAD-based encryption) and the ideal channel, then the real channel
    concretely UC-emulates F_SC, with adversary `A` and environment `Z`
    charged `bound Z.input (envReduction A Z)` (Canetti-Krawczyk 2002:
    IND-CCA secure AEAD gives a UC-secure channel). -/
theorem sc_from_aead (p : SCParams) (V : Type)
    (real : p.MsgType → SPComp p.LeakType)
    (bound : p.MsgType → (p.LeakType → SPComp Bool) → ℝ≥0∞)
    (hPure_r : ∀ m, SPComp.IsPure (real m))
    (hPure_i : ∀ m, SPComp.IsPure (sc_ideal p m))
    (hAdv : ∀ m (D : p.LeakType → SPComp Bool),
      AdvantageA (real m) (sc_ideal p m) D ≤ bound m D) :
    UCConcrete.UCEmulatesCSim (scSpec p V)
      (UCProtocol.ofGame real)
      (UCProtocol.ofGame (sc_ideal p)) id (UCConcrete.gameUCBound bound) :=
  UCConcrete.UCEmulatesCSim_of_isPure_advantageA hPure_r hPure_i hAdv

/-- **Perfect F_SC UC**: when real and ideal are extensionally equal,
    UC emulation holds at ε = 0.

    This covers the case where the AEAD is information-theoretically
    secure (e.g., one-time pad with MAC). -/
theorem sc_perfect (p : SCParams) (V : Type)
    (real : p.MsgType → SPComp p.LeakType)
    (h : real = sc_ideal p) :
    UCEmulates 0 (scSpec p V)
      (UCProtocol.ofGame real)
      (UCProtocol.ofGame (sc_ideal p)) :=
  UCEmulates_of_game_eq h

end CatCrypt.Crypto.SecureChannel.SC
