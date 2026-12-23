/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMCorrupt
public import CatCryptCore.Crypto.KeyAgreement.Curve25519DHGroup
public import CatCryptCore.Crypto.KeyAgreement.Curve25519BasePoint

/-!
# Witness of the corruption bound of secure messaging

`sm_corrupt_advantage_le` for the Diffie–Hellman CKA `dhCKA` over the subgroup `G25519 B9` of
Curve25519, with the delays `ΔFS = 2` and `ΔPCS = 1`, one-point root and chain-state types and
Boolean messages. The soundness of the sending algorithm and the form of the initialisation are the lemmas
`dhCKACoins_sound` and `dhCKA_init_eq`. Every term of the bound is the advantage of a reduction,
so its remainder is `0`.

## Main results

* `sm_corrupt_advantage_le_witness` — the bound at this instance for every adversary, with
  `0 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.ECC
open scoped ENNReal

/-- The root KDF of the witness: it ignores its input. -/
def smWitnessRoot : PRGDef (Unit × G25519 B9) (Unit × Unit) := ⟨fun _ => ((), ())⟩

/-- The chain generator of the witness: it ignores its input. -/
def smWitnessChain : PRGDef Unit (Bool × Unit) := ⟨fun _ => (false, ())⟩

/-- The AEAD of the witness: the ciphertext is the plaintext. -/
def smWitnessAEAD : AEADDef Bool Bool Unit Bool := ⟨fun _ m _ => m, fun _ c _ => some c⟩

/-- **`sm_corrupt_advantage_le` at `dhCKA (G25519 B9)`, `ΔFS = 2`, `ΔPCS = 1`, one-point root
and chain-state types and Boolean messages.** -/
theorem sm_corrupt_advantage_le_witness :
    (∀ A, type_of% (sm_corrupt_advantage_le (dhCKA (G25519 B9)) (dhCKACoins_sound (G25519 B9))
        (dhInitP (G25519 B9)) (dhCKA_init_eq (G25519 B9)) smWitnessRoot smWitnessChain
        smWitnessAEAD (ΔFS := 2) (ΔPCS := 1) (by norm_num) le_rfl A)) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨fun A => sm_corrupt_advantage_le (dhCKA (G25519 B9)) (dhCKACoins_sound (G25519 B9))
    (dhInitP (G25519 B9)) (dhCKA_init_eq (G25519 B9)) smWitnessRoot smWitnessChain
    smWitnessAEAD (ΔFS := 2) (ΔPCS := 1) (by norm_num) le_rfl A, zero_lt_one⟩

end CatCrypt.Crypto.Messaging
