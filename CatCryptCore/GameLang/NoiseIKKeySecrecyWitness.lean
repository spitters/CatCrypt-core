/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.NoiseIKKeySecrecy

/-!
# A witness of the secrecy of the Noise IK session key

The headline `ikKey_secret` applied at one-bit carriers: exponents, group elements, keys and
labels are `Bool`, the public map is the identity, and the shared value, the two derivations and
the label are exclusive or. Every replication parameter is `1`. The bound of the headline is the
snPRF-ODH advantage of a reduction of the environment, so its remainder is `0`.

## Main definitions

* `wPub`, `wDh`, `wKdf`, `wLab`, `wPrf` — the five operations at one-bit carriers.
* `wRho` — the replication parameters.

## Main results

* `ikKey_secret_witness` — `ikKey_secret` at these parameters, with remainder `0 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.NoiseIK

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.GameLang.Lib
open scoped ENNReal

/-- The public map at one-bit carriers: the identity. -/
def wPub : Bool → Bool := id

/-- The shared value at one-bit carriers: exclusive or. -/
def wDh : Bool → Bool → Bool := xor

/-- The first key derivation at one-bit carriers: exclusive or. -/
def wKdf : Bool → Bool → Bool := xor

/-- The label at one-bit carriers: exclusive or. -/
def wLab : Bool → Bool → Bool := xor

/-- The second key derivation at one-bit carriers: exclusive or. -/
def wPrf : Bool → Bool → Bool := xor

/-- The replication parameters: every parameter is `1`. -/
def wRho : ParamVal := fun _ => 1

/-- **`ikKey_secret` at one-bit carriers and `wRho`.** The bound is the snPRF-ODH advantage of
the reduction of the environment, so the remainder of the bound is `0`, and `0 < 1`. -/
theorem ikKey_secret_witness :
    Indist ((ikG₀ wPub wDh wKdf wLab wPrf).game wRho (ikEnc wPub wDh wKdf wLab wPrf)).sys
      ((ikG₁ wPub wDh wKdf wLab wPrf).game wRho (ikEnc wPub wDh wKdf wLab wPrf)).sys
      (fun _ Z => snPrfOdhAdvantage wPub (ikOdh wDh wPrf) fun pu pv => snPrfOdhRed pu pv
        (prfOdhRed (ikY wPub wDh wKdf wLab wPrf)
          (((ikCtx wPub wDh wKdf wLab wPrf).den wRho
            (ikEnc wPub wDh wKdf wLab wPrf)).prot.reduction Z))) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨ikKey_secret wPub wDh wKdf wLab wPrf wRho, zero_lt_one⟩

end CatCrypt.GameLang.NoiseIK
