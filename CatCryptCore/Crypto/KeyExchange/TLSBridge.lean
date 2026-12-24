/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Security
public import CatCryptCore.Crypto.KeyExchange.FKE

/-!
# TLS 1.3 -> F_KE Bridge

Connects the TLS 1.3 handshake UC security theorem to the standalone
ideal functionality F_KE.

The TLS ideal world samples a uniformly random application traffic secret
via HKDF, matching the F_KE guarantee that the session key is independent
of the adversary's view.

## Type Correspondence

| F_KE concept       | TLS instantiation          |
|---------------------|---------------------------|
| `KEParams.KeyType`  | `W` (application key)     |
| `KE_Leak.transcript`| `W` (server public key)   |
| `ke_ideal`          | `tls_ideal` (random key)  |

## Security Bound

  `tlsBound D` — the HKDF-Extract and HKDF-Expand advantages of the TLS reductions
  (`TLS.tls_advantage_bound`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeyExchange.TLSBridge

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.HKDF_UC
open CatCrypt.Crypto.TLS CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.KeyExchange.FKE
open scoped ENNReal

variable {W : Type} [SampleableType W] [TLSDependencies W]

/-- **TLS 1.3 realizes F_KE** (composition plumbing, simulator the adversary).

    The TLS handshake protocol concretely UC-emulates the ideal key exchange
    functionality, with the gap of every environment at most `tlsBound` at the
    distinguisher `envReduction A Z`: the HKDF-Extract and HKDF-Expand advantages of
    the TLS reductions.

    The TLS ideal world (`tls_ideal`) samples a uniformly random application
    key, matching the F_KE guarantee that session keys are independent of the
    adversary's view. -/
theorem tls_realizes_fke (V : Type) :
    UCConcrete.UCEmulatesCSim (UCSpec.ofGame W (TLSOutput W) V)
      (UCProtocol.ofGame tls_real) (UCProtocol.ofGame tls_ideal) id
      (UCConcrete.gameUCBound fun _ D => tlsBound D) :=
  tls_uc_secure_derived V

/-- **TLS + AEAD -> Secure Channel**.

    Composition: if the TLS key exchange UC-emulates F_KE at `e_ke`,
    and the subsequent AEAD transport UC-emulates F_SC at `e_aead`,
    then the composed TLS session UC-emulates F_SC at `e_ke + e_aead`.

    This is the Canetti-Krawczyk (2002) result instantiated for TLS. -/
theorem tls_to_secure_channel {hon leak : Type} (V : Type)
    (e_ke e_aead : ENNReal)
    (pi_tls pi_hybrid F_sc : hon -> SPComp (Unit ⊕ leak))
    (hKE : UCEmulates e_ke ⟨hon, Unit, leak, leak, V⟩ pi_tls pi_hybrid)
    (hAEAD : UCEmulates e_aead ⟨hon, Unit, leak, leak, V⟩ pi_hybrid F_sc) :
    UCEmulates (e_ke + e_aead) ⟨hon, Unit, leak, leak, V⟩ pi_tls F_sc :=
  UCEmulates_trans hKE hAEAD

end CatCrypt.Crypto.KeyExchange.TLSBridge
