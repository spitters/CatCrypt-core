/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.TLSChor
public import CatCryptCore.Crypto.UCFromGameConcurrentDistC

/-!
# TLS 1.3 handshake: EPP correctness and distributed UC

`tls_epp_sdist_zero` is the endpoint-projection-preservation step for the TLS
handshake choreography: the per-party ITreeN projection of `tlsChor` has
statistical distance 0 from the embedded centralized semantics.

`tls_twosided_sdist_bound` is the statistical-distance form of the two-sided TLS
security bound at the coproduct output; the statistical distance is a supremum over
distinguishers, so the bound is the supremum of `tlsBound` over them. Composing the
distance-0 EPP step with this game half along the ITreeN projection gives TLS the
projection route of the broadcast suite: `tlsChorDistCBound`, the projection against the
ideal as a `ConcurrentDistCBound` instance, from which the emulation statement follows by
instance search. A per-environment bound for the concurrent route needs the
concrete concurrent UC statement (`UCEmulatesConcurrent` carries a numeric error).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.TLSChorAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.Choreography.TLSChor
open CatCrypt.Crypto.TLS
open CatCrypt.Crypto.HKDF_UC CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.UCGame (ConcurrentDistCBound ucEmulatesConcurrentC_of_UCFromConcurrentDistC)
open CatCrypt.Crypto.UCConcrete
open UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

variable {W : Type} [SampleableType W] [TLSDependencies W]

/-! ## EPP correctness -/

/-- The ITreeN-projected TLS handshake broadcast has distance 0 from the embedded
centralized semantics. -/
theorem tls_epp_sdist_zero (gx : W) (n : Nat) (party : Party (tlsChorCfg W)) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => (tlsChor (W := W) gx).projectITreeN party n)
      (fun () => embedSPComp n (tlsChor (W := W) gx).denote) = 0 := by
  simp_all [epp_sdist_zero]

/-! ## Statistical-distance bound -/

/-- The statistical-distance bound underlying the two-sided TLS security: the
two-sided real view of `tls_twosided_real` is within `ε_extract + ε_expand` of the
ideal view, at the coproduct output. -/
theorem tls_twosided_sdist_bound :
    sdist
      (fun gx => (tls_twosided_real (W := W) gx).bind
        fun out => SPComp.pure (Sum.inr out : Unit ⊕ TLSJointOutput W))
      (fun gx => (tls_twosided_ideal (W := W) gx).bind
        fun out => SPComp.pure (Sum.inr out : Unit ⊕ TLSJointOutput W))
      ≤ ⨆ D : TLSJointOutput W → SPComp Bool, tlsBound (fun o => D (tlsJoin o)) := by
  apply le_trans (sdist_comp_right _ _ _)
  apply sdist_of_isPure_advantageA
  · simp_all [tls_twosided_real_isPure]
  · simp_all [tls_twosided_ideal_isPure]
  · intro gx D
    exact le_trans (tls_twosided_advantage_bound D gx)
      (le_iSup (fun D : TLSJointOutput W → SPComp Bool =>
        tlsBound (fun o => D (tlsJoin o))) D)

/-! ## The projection against the ideal -/

/-- The per-party ITreeN projection of the TLS handshake broadcast against the ideal two-sided
game, as a `ConcurrentDistCBound` instance at the supremum of `tlsBound` over distinguishers.
The projection flattens to the centralized semantics
(`BroadcastChor.flattenAll_projectITreeN_eq_denote`), whose distance from the ideal is
`tls_twosided_sdist_bound`. -/
instance tlsChorDistCBound (gx : W) (n : Nat) (party : Party (tlsChorCfg W)) :
    ConcurrentDistCBound choreoHandler n
      (fun () => (tlsChor (W := W) gx).projectITreeN party n)
      (fun () => embedSPComp n ((tls_twosided_ideal (W := W) gx).bind
        fun out => SPComp.pure (Sum.inr out : Unit ⊕ TLSJointOutput W)))
      (fun _ => ⨆ D : TLSJointOutput W → SPComp Bool, tlsBound (fun o => D (tlsJoin o))) := by
  refine ⟨DistCITreeN_const_iff.mpr ?_⟩
  simp only [sdistITreeN, flattenAll_embedSPComp,
    BroadcastChor.flattenAll_projectITreeN_eq_denote, tlsChor_denote_eq]
  refine le_trans ?_ tls_twosided_sdist_bound
  exact sdist_precomp_le
    (fun gx => (tls_twosided_real (W := W) gx).bind
      fun out => SPComp.pure (Sum.inr out : Unit ⊕ TLSJointOutput W))
    (fun gx => (tls_twosided_ideal (W := W) gx).bind
      fun out => SPComp.pure (Sum.inr out : Unit ⊕ TLSJointOutput W))
    (fun _ => gx)

/-- The emulation statement of the projection, by instance search from `tlsChorDistCBound`. -/
example (gx : W) (n : Nat) (party : Party (tlsChorCfg W)) :
    UCEmulatesConcurrent choreoHandler n
      (⨆ D : TLSJointOutput W → SPComp Bool, tlsBound (fun o => D (tlsJoin o)))
      (fun () => (tlsChor (W := W) gx).projectITreeN party n)
      (fun () => embedSPComp n ((tls_twosided_ideal (W := W) gx).bind
        fun out => SPComp.pure (Sum.inr out : Unit ⊕ TLSJointOutput W))) :=
  UCEmulatesConcurrentC_const_iff.mp
    (ucEmulatesConcurrentC_of_UCFromConcurrentDistC choreoHandler n _ _
      (fun _ => ⨆ D : TLSJointOutput W → SPComp Bool, tlsBound (fun o => D (tlsJoin o))))

end CatCrypt.Crypto.Choreography.TLSChorAtomic
