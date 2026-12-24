/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.PointToPointEPP
public import CatCryptCore.Crypto.OT.DualModeOT
public import CatCryptCore.Examples.SchnorrSigma

/-!
# Dual-Mode OT as a Point-to-Point Choreography

This file expresses the Dual-Mode OT protocol (Peikert-Vaikuntanathan-Waters)
as a multi-step point-to-point choreography, connecting the choreographic
framework to the UC security theorem `dualOT_uc_secure_zero`.

## Protocol Structure (as Choreography)

1. **Broadcast (Sender)**: Sample randomness `r₀` for encrypting `m₀`
2. **Point-to-point (Sender → Receiver)**: Sample randomness `r₁` for
   encrypting `m₁`, send both ciphertexts

The two sampling steps model the sender generating fresh randomness for
each message encryption. The ciphertexts `(ct₀, ct₁)` are sent to the
receiver, who can decrypt `m_σ` using the CRS trapdoor.

## Main results

* `dualOTChor` — Dual-Mode OT as 2-step `Chor`
* `dualOTChor_denote_eq` — centralized semantics = `dualOT_real`
* `dualOTChor_sender_proj` — sender's projection
* `dualOTChor_receiver_proj` — receiver's projection
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.DualModeOTChor

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.OT.DualModeOT
open CatCrypt.Examples.Schnorr
open scoped ENNReal

/-! ## Configuration -/

variable (gp : GroupParam)

/-- Choreographic configuration for Dual-Mode OT: 2 parties, scalar-valued. -/
@[reducible] def dualOTChorCfg : ChoreoConfig where
  numParties := 2
  Val := gp.Scalar

/-- The sender is party 0. -/
def ot_sender : Party (dualOTChorCfg gp) :=
  ⟨0, by show 0 < 2; omega⟩

/-- The receiver is party 1. -/
def ot_receiver : Party (dualOTChorCfg gp) :=
  ⟨1, by show 1 < 2; omega⟩

/-- Equality of the parties of the dual-mode oblivious-transfer configuration is decidable. -/
instance : DecidableEq (Party (dualOTChorCfg gp)) := inferInstance

/-! ## Dual-Mode OT Choreography -/

/-- Dual-Mode OT as a 2-step choreography.

    Step 1 (broadcast): Sender samples randomness `r₀` for encrypting `m₀`.
    Step 2 (point-to-point): Sender samples randomness `r₁` for encrypting `m₁`,
    computes both ciphertexts using `dualEnc`, and sends to receiver.

    The CRS determines which ciphertext the receiver can decrypt. -/
noncomputable def dualOTChor
    (crs : DualModeCRS gp) (input : OTInput gp) :
    Chor (dualOTChorCfg gp) (Unit ⊕ (gp.G × gp.G)) :=
  .bcast (ot_sender gp) (SPComp.sample gp.Scalar) fun r₀ =>
  .comm (ot_sender gp) (ot_receiver gp)
    (SPComp.sample gp.Scalar)
    (fun r₁ => .ret (.inr (dualEnc gp crs.pk₀ input.m₀ r₀,
                            dualEnc gp crs.pk₁ input.m₁ r₁)))
    (.ret (.inl ()))

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the choreographic Dual-Mode OT matches the
    direct protocol. Both sample two random scalars and compute ciphertexts
    using `dualEnc`. -/
theorem dualOTChor_denote_eq
    (crs : DualModeCRS gp) (input : OTInput gp) :
    (dualOTChor gp crs input).denote =
    dualOT_real gp crs input := by
  simp only [dualOTChor, Chor.denote, dualOT_real]

/-! ## Per-Party Projections -/

/-- The sender's projection: samples both random values, returns ciphertexts. -/
theorem dualOTChor_sender_proj
    (crs : DualModeCRS gp) (input : OTInput gp) :
    (dualOTChor gp crs input).projectFor (ot_sender gp) =
    SPComp.bind (SPComp.sample gp.Scalar) fun r₀ =>
    SPComp.bind (SPComp.sample gp.Scalar) fun r₁ =>
    SPComp.pure (.inr (dualEnc gp crs.pk₀ input.m₀ r₀,
                        dualEnc gp crs.pk₁ input.m₁ r₁)) := by
  simp only [dualOTChor, Chor.projectFor, ot_sender, ot_receiver]
  norm_num

/-- The receiver's projection: receives ciphertexts from sender. -/
theorem dualOTChor_receiver_proj
    (crs : DualModeCRS gp) (input : OTInput gp) :
    (dualOTChor gp crs input).projectFor (ot_receiver gp) =
    SPComp.bind (SPComp.sample gp.Scalar) fun r₀ =>
    SPComp.bind (SPComp.sample gp.Scalar) fun r₁ =>
    SPComp.pure (.inr (dualEnc gp crs.pk₀ input.m₀ r₀,
                        dualEnc gp crs.pk₁ input.m₁ r₁)) := by
  simp only [dualOTChor, Chor.projectFor, ot_sender, ot_receiver]
  norm_num

end CatCrypt.Crypto.Choreography.DualModeOTChor
