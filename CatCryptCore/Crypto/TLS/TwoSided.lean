/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Security

/-!
# Two-sided TLS 1.3: client and server agree on the session key

`tls_real` (in `Security.lean`) is the key-secrecy game over the shared
derivation. This file records the two-endpoint reading: a client and a server
each obtain the application key, and they coincide.

* `TLSJointOutput` carries both endpoints' keys and the server share.
* `tls_twosided_real`/`tls_twosided_ideal` run `tls_real`/`tls_ideal` and hand the
  single derived key to both endpoints (`tlsJoin`) — the abstract post-DDH image
  of both parties deriving from the same DH shared secret (the concrete
  commutativity is checked in `tls13-hax`: `client_server_agree_on_keys`,
  the `agreement_pbt` property tests, and the `check_client_server_agree` Kani
  harness).
* `tls_twosided_agree`: the client-key and server-key views coincide.
* `tls_twosided_proj_real`: projecting the joint output back to `TLSOutput`
  recovers `tls_real`, so the joint game inherits the key-secrecy bound.
* `tls_twosided_advantage_bound`, `tls_twosided_uc`: the joint real/ideal games satisfy
  the bound `tlsBound` of the single-key games at the distinguisher composed with
  `tlsJoin`.
-/

@[expose] public section

namespace CatCrypt.Crypto.TLS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.HKDF_UC CatCrypt.Crypto.UCDSL
open scoped ENNReal

variable {W : Type} [SampleableType W] [TLSDependencies W]

/-- Joint output of a two-party handshake: each endpoint's session key plus the
server share. -/
structure TLSJointOutput (W : Type) where
  /-- The client's derived application key. -/
  clientKey : W
  /-- The server's derived application key. -/
  serverKey : W
  /-- The server's ephemeral public key. -/
  serverPub : W

/-- Hand one derived key to both endpoints: the abstract image of the client and
the server deriving from the same shared secret. -/
def tlsJoin (o : TLSOutput W) : TLSJointOutput W :=
  { clientKey := o.appKey, serverKey := o.appKey, serverPub := o.serverPub }

/-- Project a joint output back to the client's single-key view. -/
def tlsProj (o : TLSJointOutput W) : TLSOutput W :=
  { appKey := o.clientKey, serverPub := o.serverPub }

/-- Two-party real game: run `tls_real`, then both endpoints read the key. -/
noncomputable def tls_twosided_real : W → SPComp (TLSJointOutput W) := fun gx =>
  (tls_real (W := W) gx).bind (fun o => SPComp.pure (tlsJoin o))

/-- Two-party ideal game: the shared key is uniformly random; both endpoints read
it (they still agree — on a random key). -/
noncomputable def tls_twosided_ideal : W → SPComp (TLSJointOutput W) := fun gx =>
  (tls_ideal (W := W) gx).bind (fun o => SPComp.pure (tlsJoin o))

/-- **Agreement.** The client-key view and the server-key view of the joint game
coincide: in every run both endpoints hold the same session key. -/
theorem tls_twosided_agree (gx : W) :
    (tls_twosided_real (W := W) gx).bind (fun o => SPComp.pure o.clientKey)
      = (tls_twosided_real (W := W) gx).bind (fun o => SPComp.pure o.serverKey) := by
  simp only [tls_twosided_real, tlsJoin, SPComp.bind_assoc, SPComp.pure_bind]

/-- **Projection to `tls_real`.** Reading the client's key out of the joint game
recovers `tls_real`, so the joint game carries the same key as the single-key
game. -/
theorem tls_twosided_proj_real (gx : W) :
    (tls_twosided_real (W := W) gx).bind (fun o => SPComp.pure (tlsProj o))
      = tls_real (W := W) gx := by
  simp only [tls_twosided_real, tlsJoin, tlsProj, SPComp.bind_assoc, SPComp.pure_bind]
  exact SPComp.bind_pure _

/-- Same projection for the ideal game. -/
theorem tls_twosided_proj_ideal (gx : W) :
    (tls_twosided_ideal (W := W) gx).bind (fun o => SPComp.pure (tlsProj o))
      = tls_ideal (W := W) gx := by
  simp only [tls_twosided_ideal, tlsJoin, tlsProj, SPComp.bind_assoc, SPComp.pure_bind]
  exact SPComp.bind_pure _

/-- Both joint games are heap-independent. -/
theorem tls_twosided_real_isPure (gx : W) :
    SPComp.IsPure (tls_twosided_real (W := W) gx) := by
  apply SPComp.bind_isPure (tls_real_isPure gx); intro _; exact SPComp.pure_isPure _

/-- The two-sided ideal game does not depend on the heap. -/
theorem tls_twosided_ideal_isPure (gx : W) :
    SPComp.IsPure (tls_twosided_ideal (W := W) gx) := by
  apply SPComp.bind_isPure (tls_ideal_isPure gx); intro _; exact SPComp.pure_isPure _

/-- **Two-sided advantage bound.** A joint distinguisher `D` is the single-key
distinguisher `D ∘ tlsJoin`, so its advantage is at most `tlsBound (D ∘ tlsJoin)`. -/
theorem tls_twosided_advantage_bound (D : TLSJointOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_twosided_real (W := W) gx) (tls_twosided_ideal gx) D ≤
      tlsBound (fun o => D (tlsJoin o)) := by
  calc AdvantageA (tls_twosided_real (W := W) gx) (tls_twosided_ideal gx) D
      = AdvantageA (tls_real (W := W) gx) (tls_ideal gx) (fun o => D (tlsJoin o)) := by
        simp only [tls_twosided_real, tls_twosided_ideal, AdvantageA, Advantage,
          SPComp.bind_assoc, SPComp.pure_bind]
    _ ≤ tlsBound (fun o => D (tlsJoin o)) := tls_advantage_bound _ gx

/-- **Two-sided concrete UC security** (composition plumbing, simulator the adversary).

The joint real/ideal games meet the bound of the single-key games at the distinguisher
`envReduction A Z ∘ tlsJoin`. Both endpoints therefore agree on a key whose
distinguishing advantage is bounded by the HKDF advantages of the TLS reductions. -/
theorem tls_twosided_uc (V : Type) :
    UCConcrete.UCEmulatesCSim (UCSpec.ofGame W (TLSJointOutput W) V)
      (UCProtocol.ofGame (tls_twosided_real (W := W)))
      (UCProtocol.ofGame tls_twosided_ideal) id
      (UCConcrete.gameUCBound fun _ D => tlsBound (fun o => D (tlsJoin o))) :=
  UCConcrete.UCEmulatesCSim_of_isPure_advantageA (fun gx => tls_twosided_real_isPure gx)
    (fun gx => tls_twosided_ideal_isPure gx) (fun gx D => tls_twosided_advantage_bound D gx)

end CatCrypt.Crypto.TLS
