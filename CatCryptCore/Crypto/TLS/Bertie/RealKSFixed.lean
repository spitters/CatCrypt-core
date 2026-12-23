/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKSReal
public import CatCryptCore.Crypto.TLS.Bertie.HandleHub
public import CatCryptCore.Crypto.TLS.Bertie.ExtractedGameSim

/-!
# The handshake over the key schedule of Bertie realizes the specification

The closed forms `ksKDF` of the key-schedule game of Bertie (`bertiePar`, over the functions
`ksfOf ks` and the labels `bertieLab`) are the key derivation `tlsHSpecBertie ks` of the
specification, when the Finished value is the HMAC under the finished key of the traffic secret
and the transcript hash is the identity on the digests that serve as transcripts of the game.

## Main results

* `ksKDF_bertie`: `ksKDF (ksfOf ks zero a0) bertieLab A.fin ks.hello = tlsHSpecBertie ks`.
* `sodhPar_ksfOf`: `sodhPar G (ksfOf ks zero a0) bertieLab u O = bertiePar G ks zero a0 u O`.
* `tlsRealKS_realizes_bertie`: the handshake over the real key-schedule game of `bertiePar`
  realizes, at distance `0`, the real handshake whose key derivation is `tlsHSpecBertie ks`,
  with the `kdf` event answered `ack`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.AKE.TLSSquare CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.Crypto.AKE.X3DHSquare (fixedKDF)
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab rfcLab sodhSource)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open Spec
open CatCrypt.Crypto.TLS.Bertie.HandleHub (ksfOf bertiePar)

variable {Sc W Hs VK SK Sig Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Hs] [DecidableEq Sec]

/-- **The closed forms of the key schedule of Bertie are the key derivation of the
specification.** At digests as transcripts (`ks.th = id`) and Finished values
`A.fin k t = ks.hmac (ks.fk k) (ks.th t)`, the key derivation `ksKDF` over the functions
`ksfOf ks zero a0` and the labels of Bertie, with the hello prefix `ks.hello`, is
`tlsHSpecBertie ks`. -/
theorem ksKDF_bertie (ks : TlsKS W Hs Hs Sec) (zero : Sec) (a0 : Hs)
    (fin : Sec → Hs → Sec) (hth : ∀ t, ks.th t = t)
    (hfin : ∀ k t, fin k t = ks.hmac (ks.fk k) (ks.th t)) :
    ksKDF (ksfOf ks zero a0) bertieLab fin ks.hello = tlsHSpecBertie ks := by
  funext x
  obtain ⟨l, t, z⟩ := x
  cases l <;>
    simp [ksKDF, tlsHSpecBertie, tlsHSpec, hsOf, msOf, chtV, shtV, catV, satV, eamV, rmV, hsV,
      hsaltV, asV, esaltV, esV, ksfOf, labS, bertieLab, rfcLab, hth, hfin]

/-- The parameters of the key-schedule game over the group `G` at the functions `ksfOf ks` and
the labels of Bertie are `bertiePar`. -/
theorem sodhPar_ksfOf (G : DHGroup Sc W) (ks : TlsKS W Hs Hs Sec) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) :
    sodhPar G (ksfOf ks zero a0) bertieLab u O = bertiePar G ks zero a0 u O := rfl

variable [Fintype Sec] [Nonempty Sec]

/-- **The handshake over the key schedule of Bertie realizes the specification.** The real
handshake over the real key-schedule game of `bertiePar` realizes, at distance `0`, the real
handshake with the key derivation `tlsHSpecBertie ks`, the `kdf` event answered `ack`. The
hypotheses are the labels of Bertie at the eight expanded names (`hlabs`), the six traffic and
application names as outputs (`hO`), the hello law of the transcript operations (`hh`), and the
identification of the transcript hash and of the Finished value with those of `ks`. -/
theorem tlsRealKS_realizes_bertie (G : DHGroup Sc W) (ks : TlsKS W Hs Hs Sec) (zero : Sec)
    (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (A : KSAlg W Hs VK SK Sig Sec)
    (hth : ∀ t, ks.th t = t) (hfin : ∀ k t, A.fin k t = ks.hmac (ks.fk k) (ks.th t))
    (hlabs : LabsOK bertieLab) (hO : OutsOK O) (hh : HelloLaw A ks.hello) :
    Realizes (tlsRealKS A (bertiePar G ks zero a0 u O))
      ((OProt.oracle (Q := TOEv W Hs Sig Sec) (A := TOOut W VK SK Sig Sec)).sys
        (gameKAck (fixedKDF (tlsHSpecBertie ks)) (realAlg G A))) (fun _ _ => 0) := by
  have h := tlsRealKS_realizes_fixed G (ksfOf ks zero a0) bertieLab u O A ks.hello hlabs hO hh
  have e := ksKDF_bertie ks zero a0 A.fin hth hfin
  unfold ksFixed at h
  rw [e] at h
  exact h

end CatCrypt.Crypto.TLS.Bertie
