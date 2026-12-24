/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapUC
public import CatCryptCore.Crypto.KeyExchange.TLSBridge

/-!
# Capability-Lattice Realization of TLS

TLS realizes the `secure` channel (F_SC) from the `auth` channel: the TLS handshake
plus AEAD record layer UC-emulates F_SC at `e_ke + e_aead`
(`TLSBridge.tls_to_secure_channel`). This file packages that emulation as a
`ChannelRealization auth secure` through the general layer
`Choreography/ChannelCapUC.lean`, the capability-lattice climb `auth → secure`
closing the `read` axis.

Separated from `Choreography/ChannelCapPrimeProtocols.lean` to isolate the import
weight of `TLS.Security`, pulled in transitively by `TLSBridge`.

## References

* Canetti, Krawczyk. *Universally Composable Notions of Key Exchange and Secure
  Channels*. Eurocrypt 2002.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-- TLS realizes the `secure` channel from the `auth` channel: the handshake plus
    AEAD record layer UC-emulates F_SC at `e_ke + e_aead`, packaged as the
    capability-lattice climb `auth → secure`. -/
theorem tls_channel_realization {hon leak : Type} (V : Type) (e_ke e_aead : ℝ≥0∞)
    (pi_tls pi_hybrid F_sc : hon → SPComp (Unit ⊕ leak))
    (hKE : UCEmulates e_ke ⟨hon, Unit, leak, leak, V⟩ pi_tls pi_hybrid)
    (hAEAD : UCEmulates e_aead ⟨hon, Unit, leak, leak, V⟩ pi_hybrid F_sc) :
    ChannelRealization ChannelCap.auth ChannelCap.secure (e_ke + e_aead)
      ⟨hon, Unit, leak, leak, V⟩ pi_tls F_sc :=
  ChannelRealization.of_ucEmulates secure_le_auth
    (CatCrypt.Crypto.KeyExchange.TLSBridge.tls_to_secure_channel V e_ke e_aead
      pi_tls pi_hybrid F_sc hKE hAEAD)

end CatCrypt.Crypto.Choreography
