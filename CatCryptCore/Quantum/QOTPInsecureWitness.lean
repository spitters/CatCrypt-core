/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QOTPInsecure

/-!
# Witness of the quantum one-time pad over an insecure channel

`qotpInsecure_realizesSimQ` at one qubit.

## Main results

* `qotpInsecure_realizesSimQ_witness` — the one-qubit one-time pad over an insecure quantum
  channel realizes the confidential channel with Pauli tampering behind `eprSim 1` at
  distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.QOTPInsecure

open CatCrypt.Quantum.ReactiveUC

/-- **`qotpInsecure_realizesSimQ` at `n = 1`.** -/
theorem qotpInsecure_realizesSimQ_witness :
    QRealizesSimQ (insReal 1) (confIdeal 1) (eprSim 1) 0 :=
  qotpInsecure_realizesSimQ

end CatCrypt.Quantum.QOTPInsecure
