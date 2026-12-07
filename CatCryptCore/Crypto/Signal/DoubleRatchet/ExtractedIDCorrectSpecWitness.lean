/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.DoubleRatchet.ExtractedIDCorrectSpec

/-!
# Witness of immediate decryption at the X25519 specification

`immediate_decryption_x25519_spec` at the associated data `Unit`, the empty encoding of
associated data, the zero root key and the zero plaintexts.

## Main results

* `immediate_decryption_x25519_spec_witness` — the two parties of the X25519 specification run
  the honest message sequences of `aliceIO` and `bobIO` at these parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedIDCorrectSpec

open CatCrypt.Crypto.ECC CatCrypt.Hax.ReprBridge
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedIDCorrect
open Doubleratchet

/-- **`immediate_decryption_x25519_spec` at `AD = Unit`, `encAD = fun _ => #[]`, the zero root
key and the zero plaintexts.** -/
theorem immediate_decryption_x25519_spec_witness :
    (∃ sA, partyRun DrSpec ((fun _ : Unit => (#[] : Array Int)) ()) 32
        (ratchet_init_alice (D := DrSpec) (vecToArrayInt (Vector.replicate 32 (0 : UInt8)))
          (epochPk 0) (vecToArrayInt (epochKey 1).1) (epochPk 1))
        ((aliceIO (Vector.replicate 32 0) () fun _ _ => Vector.replicate 32 0).map Prod.fst) =
      some (sA, (aliceIO (Vector.replicate 32 0) () fun _ _ => Vector.replicate 32 0).map
        Prod.snd)) ∧
    ∃ sB, partyRun DrSpec ((fun _ : Unit => (#[] : Array Int)) ()) 32
        (ratchet_init_bob (vecToArrayInt (Vector.replicate 32 (0 : UInt8)))
          (vecToArrayInt (epochKey 0).1) (epochPk 0))
        ((bobIO (Vector.replicate 32 0) () fun _ _ => Vector.replicate 32 0).map Prod.fst) =
      some (sB, (bobIO (Vector.replicate 32 0) () fun _ _ => Vector.replicate 32 0).map
        Prod.snd) :=
  immediate_decryption_x25519_spec (fun _ : Unit => (#[] : Array Int)) (Vector.replicate 32 0) ()
    fun _ _ => Vector.replicate 32 0

end CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedIDCorrectSpec
