/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.Relational

/-!
# Witness of the one-time-pad channel emulation

`otp_emulatesΩ` at the group `ZMod 2`.

## Main results

* `otp_emulatesΩ_witness` — the one-bit one-time-pad channel emulates its ideal functionality.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Party

open CatCrypt.Core CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCLoopbackObservation
open CatCrypt.Crypto.UCLoopbackOpenTheory CatCrypt.Crypto.OpenTheoryObs

/-- **`otp_emulatesΩ` at `G = ZMod 2`.** -/
theorem otp_emulatesΩ_witness :
    EmulatesΩ (sysObj (Prog.loopSys (OTPProg.otpReal (ZMod 2)) ()))
      (sysObj (Prog.loopSys (OTPProg.otpIdeal (ZMod 2)) ())) :=
  OTPProg.otp_emulatesΩ (ZMod 2)

end CatCrypt.Crypto.Party
