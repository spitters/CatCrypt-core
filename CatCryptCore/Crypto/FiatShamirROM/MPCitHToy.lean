/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitH

/-!
# A two-party MPC decomposition of the identity on `Unit`

The decomposition `unitDecomp` of the identity map on `Unit` with two parties: every view,
tape and simulator tape is `()`, the verifier's test accepts every view and the
reconstruction returns `()`. It is sound and perfectly `1`-private. The parameters
`unitParams` run one repetition with salts `Unit` and digests `Fin 16`, and `unitParamsAdversary`
is the adversary that outputs a fixed forgery without queries.

## Main definitions

* `unitDecomp` — the MPC decomposition of the identity on `Unit` with two parties
* `unitParams` — the decomposition with one repetition, salts `Unit` and digests `Fin 16`
* `unitParamsAdversary` — the query-free EUF-CMA adversary on messages `Unit`

## Main results

* `unitDecomp_sound` — `unitDecomp` is `2`-special sound
* `unitDecomp_private` — `unitDecomp` is perfectly `1`-private
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

/-- The MPC decomposition of the identity on `Unit` with `K + 1 = 2` parties: views, tapes
and simulator tapes are `()`, the test accepts and the reconstruction returns `()`. -/
noncomputable abbrev unitDecomp : Decomp where
  X := Unit
  Y := Unit
  gen := PMF.pure ()
  F := id
  K := 1
  View := Unit
  Tape := Unit
  SimTape := Unit
  views _ _ _ := ()
  check _ _ _ := true
  recon _ _ := ()
  sim _ _ _ _ := ()

/-- `unitDecomp` is `2`-special sound: every reconstruction is a preimage of `()`. -/
theorem unitDecomp_sound : unitDecomp.Sound := fun _ _ _ => rfl

/-- `unitDecomp` is perfectly `1`-private: honest and simulated views are both `()`. -/
theorem unitDecomp_private : unitDecomp.Private := fun _ _ => rfl

/-- The parameters over `unitDecomp`: one repetition, salts `Unit` and digests `Fin 16`. -/
noncomputable abbrev unitParams : Params where
  D := unitDecomp
  T := 1
  Salt := Unit
  Dig := Fin 16

/-- The EUF-CMA adversary on messages `Unit` that asks no query and outputs the message `()`
with the signature of challenge vector `0`, opened views `()` and digests `0`. -/
noncomputable def unitParamsAdversary : (unitParams.protocol Unit).Adversary 0 0 where
  run _ := .ret ((), (fun _ => 0, fun _ => (fun _ => ((), ()), 0)))
  isQueryBound _ := trivial

end CatCrypt.Crypto.FiatShamirROM.MPCitH
