/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Examples.Cryptobox.GameHopping

/-!
# Witnesses of the Cryptobox hop chain

`pkae_game_hopping` and `cryptobox_security_full` quantify over the type record
`CryptoTypes`, a linear order on its public keys, a NIKE `N`, a nonce-based symmetric
encryption scheme `E`, a key injection `I` and a PKAE adversary `A`. The record `boolCT` takes
`Bool` for every type; `boolNIKE` samples a key pair and derives the shared key `pk xor sk`,
`boolNBSES` encrypts by `xor` with the key and `boolInj` is the identity. The theorems here apply
both headlines at these parameters for every adversary. In `cryptobox_security_full` the bounds
of the four hypotheses are the advantages they bound: `pkey_eps` is the larger of the two PKEY
advantages of `R_PKEY`, `nike_eps` and `ae_eps` are `nikeStepAdvantage` and `aeStepAdvantage`.
Both bounds consist of advantages of the adversary and of its reductions only.

## Main results

* `pkae_game_hopping_witness` — the three-step decomposition at the `Bool` instance
* `cryptobox_security_full_witness` — the four-hop bound at the `Bool` instance
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Examples.CryptoboxWitness

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.Cryptobox

/-- The type record with `Bool` as public keys, secret keys, shared keys, nonces, messages and
ciphertexts. -/
abbrev boolCT : CryptoTypes where
  PK := Bool
  SK := Bool
  SharedKey := Bool
  Nonce := Bool
  M := Bool
  C := Bool

attribute [local instance] boolCT

/-- The linear order of `Bool` on the public keys of `boolCT`. -/
instance boolPKOrder : LinearOrder boolCT.PK := inferInstanceAs (LinearOrder Bool)

/-- The NIKE over `boolCT` that samples a uniform key pair and derives the shared key
`pk xor sk`. -/
noncomputable def boolNIKE : NIKEScheme where
  pkgen := SPComp.sample (Bool × Bool)
  sharedkey pk sk := xor pk sk

/-- The symmetric scheme over `boolCT` that encrypts and decrypts by `xor` with the key. -/
noncomputable def boolNBSES : NBSES where
  enc k m _ := SPComp.pure (xor k m)
  dec k c _ := SPComp.pure (some (xor k c))

/-- The identity key injection over `boolCT`. -/
def boolInj : KeyInjection where
  encode k := k
  decode k := k
  cancels _ := rfl

/-- **Witness of `pkae_game_hopping`.** At the `Bool` instance, the PKAE advantage of every
adversary `A` is at most the PKEY advantages of the reductions `R_PKEY` on the real and ideal
sides plus the distance of the collision-checking games `PKAE_cc` on the two sides. -/
theorem pkae_game_hopping_witness (A : PKAEOracles → SPComp Bool) :
    pkaeAdvantage boolNIKE boolNBSES boolInj A ≤
      pkeyAdvantage boolNIKE (R_PKEY boolNIKE boolNBSES boolInj false A) +
      Advantage (PKAE_cc boolNIKE boolNBSES boolInj false A)
        (PKAE_cc boolNIKE boolNBSES boolInj true A) +
      pkeyAdvantage boolNIKE (R_PKEY boolNIKE boolNBSES boolInj true A) :=
  pkae_game_hopping boolNIKE boolNBSES boolInj A

/-- **Witness of `cryptobox_security_full`.** At the `Bool` instance, with each hypothesis
discharged by the advantage it bounds, the PKAE advantage of every adversary `A` is at most
twice the larger PKEY advantage of the two reductions `R_PKEY`, plus the NIKE step advantage and
the AE step advantage. -/
theorem cryptobox_security_full_witness (A : PKAEOracles → SPComp Bool) :
    pkaeAdvantage boolNIKE boolNBSES boolInj A ≤
      2 * max (pkeyAdvantage boolNIKE (R_PKEY boolNIKE boolNBSES boolInj false A))
        (pkeyAdvantage boolNIKE (R_PKEY boolNIKE boolNBSES boolInj true A)) +
      nikeStepAdvantage boolNIKE boolNBSES boolInj A +
      aeStepAdvantage boolNIKE boolNBSES boolInj A :=
  cryptobox_security_full boolNIKE boolNBSES boolInj A _ _ _ (le_max_left _ _)
    (le_max_right _ _) le_rfl le_rfl

end CatCrypt.Examples.CryptoboxWitness
