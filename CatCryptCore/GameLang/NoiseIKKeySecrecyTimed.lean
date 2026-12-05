/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.NoiseIKKeySecrecy
public import CatCryptCore.GameLang.SeqTimed

/-!
# Running time of the reductions of the IK key-secrecy sequence

The time certificate `Seq.TimeCert` of the reductions of the `crypto` step of `ikSteps`, from
`Seq.timeCert`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.NoiseIK

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.GameLang.Lib

variable {X P K M : Type} [DecidableEq X] [Inhabited X] [Fintype X] [Nonempty X]
  [DecidableEq P] [Inhabited P] [DecidableEq K] [Inhabited K] [Fintype K] [Nonempty K]
  [DecidableEq M] [Inhabited M]
variable (pub : X → P) (dh : X → P → P) (kdf : P → P → K) (lab : K → P → M) (prf : M → P → K)

/-- **The time certificate of the IK sequence**: the reductions of its `crypto` step are priced
by `Seq.timeCert`. -/
theorem ikSteps_timeCert (ρ : ParamVal) :
    Seq.TimeCert ρ (ikEnc pub dh kdf lab prf) (ikSteps pub dh kdf lab prf) :=
  Seq.timeCert _ _ _

end CatCrypt.GameLang.NoiseIK
