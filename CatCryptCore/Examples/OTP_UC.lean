/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.UCFromGame

/-!
# UC Security of the One-Time Pad

This file proves that the One-Time Pad (OTP) over `Bool` is UC-secure:
the real protocol (encrypt with random key) UC-emulates the ideal functionality
(output random ciphertext) with statistical error ε = 0.

## Main definitions

* `otpReal` — real OTP protocol: encrypt message with random key
* `otpIdeal` — ideal functionality: output random ciphertext
* `otpSpec` — UC specification for one-time encryption

## Main results

* `otpReal_eq_otpIdeal` — the real and ideal protocols are extensionally equal
* `otpProtocolEq` — the protocol pair as a `ProtocolEq` instance
* `otp_uc_secure` — `UCEmulates 0`, the `UCFromProtocol` statement of
  `otpProtocolEq`

## Proof strategy

The equality is the XOR bijection argument at the `SDistr` level:
sampling a uniform key `k` and outputting `xor k m` has the same distribution
as sampling a uniform ciphertext, because `xor · m` is a bijection on `Bool`.
-/

@[expose] public section

namespace CatCrypt.Examples.OTP_UC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

/-! ## XOR bijection on Bool (self-contained, avoids importing relational framework) -/

/-- XOR with a fixed `Bool` is a bijection. -/
def xorBij (m : Bool) : Bool ≃ Bool where
  toFun k := xor k m
  invFun c := xor c m
  left_inv k := by cases k <;> cases m <;> rfl
  right_inv c := by cases c <;> cases m <;> rfl

/-! ## UC Specification -/

/-- UC specification for one-time encryption over `Bool`.

    - `hon = Bool` (message)
    - `out = Unit` (no separate honest output in the security game)
    - `leak = sim_if = Bool` (ciphertext / simulated ciphertext)
    - `view = V` (adversary-chosen output type) -/
def otpSpec (V : Type) : UCSpec :=
  ⟨Bool, Unit, Bool, Bool, V⟩

/-! ## Real and Ideal Protocols -/

/-- OTP real protocol: encrypt message with uniform random key.
    The ciphertext goes through the `.inr` (leak/adversary) channel. -/
noncomputable def otpReal (m : Bool) : SPComp (Unit ⊕ Bool) :=
  SPComp.bind (SPComp.sample Bool) fun k => SPComp.pure (.inr (xor k m))

/-- Ideal encryption functionality: output uniform random ciphertext.
    The message is ignored; the ciphertext is independent of input. -/
noncomputable def otpIdeal (_ : Bool) : SPComp (Unit ⊕ Bool) :=
  SPComp.bind (SPComp.sample Bool) fun c => SPComp.pure (.inr c)

/-! ## Main Theorems -/

/-- The OTP real protocol equals the ideal functionality as `SPComp` functions.

    This is the XOR bijection argument: `xor · m` is a bijection on `Bool`,
    so sampling `k` uniformly and outputting `xor k m` gives the same distribution
    as sampling a random ciphertext directly.

    The proof factors through `SDistr.uniform_bind_bij`: applying a bijection
    to a uniform distribution yields the same uniform distribution. -/
theorem otpReal_eq_otpIdeal : otpReal = otpIdeal := by
  funext m h
  simp only [otpReal, otpIdeal]
  rw [SPComp.sample_bind_pure, SPComp.sample_bind_pure]
  -- Goal: (uniform Bool).bind (fun k => pure (Sum.inr (xor k m), h))
  --     = (uniform Bool).bind (fun c => pure (Sum.inr c, h))
  exact SDistr.uniform_bind_equiv_comp (xorBij m) (fun c => SDistr.pure (Sum.inr c, h))

open CatCrypt.Crypto.UCGame in
/-- The real and ideal OTP protocols are equal, from `otpReal_eq_otpIdeal`. -/
instance otpProtocolEq : ProtocolEq otpReal otpIdeal := ⟨otpReal_eq_otpIdeal⟩

open CatCrypt.Crypto.UCGame in
/-- OTP UC emulation at `ε = 0` with the adversary as simulator, the
    `UCFromProtocol` statement of `otpProtocolEq`. -/
theorem otp_uc_secure (V : Type) :
    UCEmulates 0 (otpSpec V) otpReal otpIdeal :=
  UCFromProtocol.uc

end CatCrypt.Examples.OTP_UC
