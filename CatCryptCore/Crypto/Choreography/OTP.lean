/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Examples.OTP_UC

/-!
# One-Time Pad as a Broadcast Choreography

This file expresses the One-Time Pad (OTP) encryption protocol as a broadcast
choreography and derives its UC security from the EPP framework.

## Protocol

Alice holds a message `m : Bool`. She samples a key `k : Bool` and broadcasts
the ciphertext `xor k m`. In the broadcast choreography model, all parties see
the ciphertext (this models adversarial access to the communication channel).

## Main results

* `otpChor` — the OTP expressed as a `BroadcastChor`
* `otpChor_denote_eq` — centralized semantics matches `otpReal`
* `otp_epp_uc` — EPP gives UC security at distance 0
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.OTP

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open CatCrypt.Crypto.Choreography
open CatCrypt.Examples.OTP_UC
open scoped ENNReal

/-! ## Configuration -/

/-- Single-party configuration with `Bool` values (key/ciphertext). -/
@[reducible] def otpCfg : ChoreoConfig where
  numParties := 1
  Val := Bool

/-- The encryptor (Alice). -/
def encryptor : Party otpCfg := ⟨0, by simp [otpCfg]⟩

/-! ## Choreography Definition -/

/-- The OTP as a broadcast choreography parameterized by message `m`:
    Alice samples key `k`, broadcasts ciphertext `xor k m`. -/
noncomputable def otpChor (m : Bool) :
    BroadcastChor otpCfg (Unit ⊕ Bool) :=
  .act encryptor (SPComp.sample Bool) fun k =>
  .ret (.inr (xor k m))

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the choreography matches `otpReal`. -/
theorem otpChor_denote_eq (m : Bool) :
    (otpChor m).denote = otpReal m := by
  simp only [otpChor, BroadcastChor.denote, otpReal]

/-- The choreography's centralized semantics equals the ideal OTP. -/
theorem otpChor_denote_eq_ideal (m : Bool) :
    (otpChor m).denote = otpIdeal m := by
  rw [otpChor_denote_eq]
  exact congrFun otpReal_eq_otpIdeal m

/-! ## UC Security via EPP -/

set_option maxHeartbeats 400000 in
/-- The ITreeN-projected OTP UC-emulates the ideal at distance 0.
    This combines:
    1. OTP correctness (`otpReal_eq_otpIdeal`)
    2. EPP correctness (`epp_uc_zero_from_eq`)
    At `choreoHandler`, which answers the one event round by `pure ()`, this is projection
    correctness: the projection at one party has the joint distribution of the choreography; it
    has no network adversary. The network statement is the SUC route (`Choreography/SUCtoUC.lean`).
    (composition plumbing) -/
theorem otp_epp_uc (m : Bool) (n : Nat) (party : Party otpCfg) :
    UCEmulatesConcurrent choreoHandler n 0
      (fun () => (otpChor m).projectITreeN party n)
      (fun () => embedSPComp n (otpIdeal m)) := by
  exact epp_uc_zero_from_eq (otpChor m) (fun () => otpIdeal m) n party
    (otpChor_denote_eq_ideal m)

end CatCrypt.Crypto.Choreography.OTP
