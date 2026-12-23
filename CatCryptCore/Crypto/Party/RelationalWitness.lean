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

/-- **`Prog.RelTriple.emulatesΩ_wire` at the one-bit one-time-pad channel.** -/
theorem emulatesΩ_wire_witness :
    ∃ (f : Interaction.PortBoundary.Hom (ioBoundary (ZMod 2) (ZMod 2))
        ((ioBoundary (ZMod 2) (ZMod 2)).tensor Interaction.PortBoundary.empty))
      (g : Interaction.PortBoundary.Hom (ioBoundary (ZMod 2) (ZMod 2))
        (Interaction.PortBoundary.empty.swap.tensor (ioBoundary (ZMod 2) (ZMod 2)))),
    EmulatesΩ
      (loopOpenTheory.wire
        (loopOpenTheory.map f (sysObj (Prog.toSys (OTPProg.otpReal (ZMod 2) ()))))
        (loopOpenTheory.map g (sysObj (Prog.toSys (OTPProg.otpReal (ZMod 2) ())))))
      (loopOpenTheory.wire
        (loopOpenTheory.map f (sysObj (Prog.toSys (OTPProg.otpIdeal (ZMod 2) ()))))
        (loopOpenTheory.map g (sysObj (Prog.toSys (OTPProg.otpIdeal (ZMod 2) ()))))) := by
  refine ⟨⟨⟨Sum.elim id (fun x => nomatch x), fun a => ?_⟩, ⟨Sum.inl, fun a => ?_⟩⟩,
    ⟨⟨Sum.elim (fun x => nomatch x) id, fun a => ?_⟩, ⟨Sum.inr, fun a => ?_⟩⟩, ?_⟩
  · rcases a with a | a
    · exact id
    · exact nomatch a
  · exact id
  · rcases a with a | a
    · exact nomatch a
    · exact id
  · exact id
  · exact Prog.RelTriple.emulatesΩ_wire _ _ (OTPProg.otp_relTriple (ZMod 2) () ())
      (OTPProg.otp_relTriple (ZMod 2) () ())

end CatCrypt.Crypto.Party
