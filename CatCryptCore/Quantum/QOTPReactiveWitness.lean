/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QOTPReactive

/-!
# Witness of the reactive quantum one-time pad

`qotp_realizesSim` at one qubit.

## Main results

* `qotp_realizesSim_witness` — the one-qubit one-time pad over the authenticated quantum channel
  realizes the ideal secure quantum channel behind `qotpSim 1` at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.QOTPReactive

open CatCrypt.Quantum.ReactiveUC

/-- **`qotp_realizesSim` at `n = 1`.** -/
theorem qotp_realizesSim_witness :
    QRealizesSim (qotpReal 1) (qotpIdeal 1) (qotpSim 1) 0 :=
  qotp_realizesSim

end CatCrypt.Quantum.QOTPReactive
