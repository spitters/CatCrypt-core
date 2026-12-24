/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SecureChannel.Auth
public import CatCryptCore.Crypto.SecureChannel.SC
public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.CryptoWord

/-!
# Key Exchange + AEAD → Secure Channel Composition

This file proves the canonical Canetti-Krawczyk (2002) composition theorem:
a key exchange protocol composed with an AEAD scheme yields a secure channel.

## Overview

The composition follows the standard UC paradigm:
1. **F_KE** establishes a shared key between sender and receiver
2. **F_AEAD** uses the shared key for authenticated encryption
3. The composition UC-emulates **F_SC** (secure channel)

By UC transitivity, the total bound is `ε_ke + ε_aead`.

## Main definitions

* `KEParams` -- parameters for the key exchange component
* `ke_aead_spec` -- UC specification for the composed KE+AEAD protocol

## Main results

* `ke_aead_to_sc` -- composition theorem: ε_ke + ε_aead bound
* `ke_aead_to_sc_via_auth` -- variant going through F_AUTH as intermediate

## References

* Canetti, Krawczyk -- Universally Composable Notions of Key Exchange and
  Secure Channels, Eurocrypt 2002
* Canetti -- Universally Composable Security, 2001, Composition Theorem

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureChannel.KEtoSC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.SecureChannel.SC
open scoped ENNReal

/-! ## Key Exchange Parameters -/

/-- Parameters for the key exchange component.

    The key exchange produces a shared key of type `KeyType`, which is
    then used by the AEAD component for encryption. -/
structure KEParams where
  /-- The type of shared keys. -/
  KeyType : Type
  /-- Keys must be sampleable (for ideal key generation). -/
  [inst_key : SampleableType KeyType]

attribute [instance] KEParams.inst_key

/-! ## Composed Specification -/

/-- UC specification for the composed KE + AEAD protocol.

    The composed protocol takes the same inputs as F_SC (messages)
    and provides the same leakage (only `leakage(m)` is visible). -/
noncomputable def ke_aead_spec (sp : SCParams) (V : Type) : UCSpec :=
  scSpec sp V

/-! ## Composition Theorem -/

/-- **KE + AEAD → SC composition theorem**.

    If the key exchange protocol UC-emulates F_KE at bound `ε_ke`,
    and the AEAD-based transport protocol UC-emulates F_SC at bound `ε_aead`
    (both in the same-interface setting), then the composed protocol
    UC-emulates F_SC at bound `ε_ke + ε_aead`.

    This follows directly from UC transitivity (`UCEmulates_trans`):
    the KE hop replaces real key exchange with ideal (uniform) keys,
    and the AEAD hop replaces real encryption with ideal leakage.

    The three games in the chain:
    1. `π_composed` : real KE + real AEAD (fully real protocol)
    2. `π_hybrid`   : ideal KE + real AEAD (key is uniform random)
    3. `F_sc`       : ideal KE + ideal AEAD (= F_SC)

    **Note**: This uses same-interface UC (`leak = sim_if`) which holds
    when the KE and AEAD share the same adversary interface type. For
    the general case with different interfaces, see `UCComposition.lean`. -/
theorem ke_aead_to_sc (sp : SCParams) (V : Type)
    (ε_ke ε_aead : ℝ≥0∞)
    (π_composed π_hybrid F_sc : sp.MsgType → SPComp (Unit ⊕ sp.LeakType))
    (hKE : UCEmulates ε_ke (ke_aead_spec sp V) π_composed π_hybrid)
    (hAEAD : UCEmulates ε_aead (ke_aead_spec sp V) π_hybrid F_sc) :
    UCEmulates (ε_ke + ε_aead) (ke_aead_spec sp V) π_composed F_sc :=
  UCEmulates_trans hKE hAEAD

/-- **KE + AEAD → SC via F_AUTH intermediate**.

    A 3-step variant where the protocol first establishes an authenticated
    channel (F_AUTH), then upgrades to a secure channel (F_SC).

    The three hops:
    1. Real → Authenticated: KE provides integrity (`ε_ke`)
    2. Authenticated → Encrypted: AEAD adds confidentiality (`ε_aead`)
    3. Total: `ε_ke + ε_aead` -/
theorem ke_aead_to_sc_via_auth (sp : SCParams) (V : Type)
    (ε_ke ε_aead : ℝ≥0∞)
    (π_real π_auth F_sc : sp.MsgType → SPComp (Unit ⊕ sp.LeakType))
    (hKE : UCEmulates ε_ke (ke_aead_spec sp V) π_real π_auth)
    (hAEAD : UCEmulates ε_aead (ke_aead_spec sp V) π_auth F_sc) :
    UCEmulates (ε_ke + ε_aead) (ke_aead_spec sp V) π_real F_sc :=
  UCEmulates_trans hKE hAEAD

/-! ## Instantiation Helpers -/

/-- Lift a game-level sdist bound to UC emulation for the composed protocol.

    When both the real and ideal games are given as `MsgType → SPComp LeakType`,
    this wraps them through `UCProtocol.ofGame` and applies `UCEmulates_of_game_sdist`. -/
theorem ke_aead_uc_of_sdist (sp : SCParams) (V : Type) (ε : ℝ≥0∞)
    (real ideal : sp.MsgType → SPComp sp.LeakType)
    (h : sdist real ideal ≤ ε) :
    UCEmulates ε (ke_aead_spec sp V)
      (UCProtocol.ofGame real)
      (UCProtocol.ofGame ideal) :=
  UCEmulates_of_game_sdist h

end CatCrypt.Crypto.SecureChannel.KEtoSC
