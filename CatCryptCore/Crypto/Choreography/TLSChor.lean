/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.TLS.TwoSided

/-!
# TLS 1.3 handshake as a broadcast choreography

`tlsChor` renders the two-sided TLS 1.3 handshake as a one-step broadcast
choreography: the client runs `tls_twosided_real` and broadcasts the joint
endpoint output to the two parties. `tlsChor_denote_eq` identifies the
centralized semantics with `tls_twosided_real` (delivered on the `.inr` branch of
the coproduct `Unit ⊕ TLSJointOutput W`).

The crypto core is `tls_twosided_real` over `TLSDependencies` (a client and a
server both derive the application key from the shared DH secret and agree on it,
`tls_twosided_agree`). The single-key view is recovered by `tls_twosided_proj_real`.

The projection route (`tls_epp_sdist_zero`, `tlsChorDistCBound`) is in `TLSChorAtomic.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.TLSChor

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.TLS
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

variable {W : Type} [SampleableType W] [TLSDependencies W]

/-! ## Configuration -/

/-- Choreographic configuration for the TLS handshake broadcast: 2 parties
(client and server), the joint endpoint output as the communicated value. -/
@[reducible] def tlsChorCfg (W : Type) : ChoreoConfig where
  numParties := 2
  Val := TLSJointOutput W

/-- The client is party 0. -/
def tlsClient (W : Type) : Party (tlsChorCfg W) := ⟨0, by show 0 < 2; omega⟩

/-- The server is party 1. -/
def tlsServer (W : Type) : Party (tlsChorCfg W) := ⟨1, by show 1 < 2; omega⟩

/-! ## Choreography -/

/-- The two-sided TLS 1.3 handshake as a one-step broadcast: the client runs
`tls_twosided_real` and broadcasts the joint endpoint output to the two parties. -/
noncomputable def tlsChor (gx : W) :
    BroadcastChor (tlsChorCfg W) (Unit ⊕ TLSJointOutput W) :=
  .act (tlsClient W) (tls_twosided_real (W := W) gx) fun out => .ret (.inr out)

/-! ## Semantic equivalence -/

/-- The centralized semantics of the choreography is the two-sided real view of
`tls_twosided_real` (the joint endpoint output delivered on the `.inr` branch). -/
theorem tlsChor_denote_eq (gx : W) :
    (tlsChor (W := W) gx).denote
      = (tls_twosided_real (W := W) gx).bind (fun out => SPComp.pure (.inr out)) := by
  simp only [tlsChor, BroadcastChor.denote]

end CatCrypt.Crypto.Choreography.TLSChor
