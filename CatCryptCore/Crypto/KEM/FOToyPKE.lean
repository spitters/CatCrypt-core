/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKE.Games
public import CatCryptCore.Crypto.KEM.Games

/-!
# A toy public-key encryption scheme for the Fujisaki–Okamoto instances

The identity scheme on `Bool`: one key pair `((), ())`, encryption returns the message and
decryption returns the ciphertext. Its decryption never fails, so both correctness terms are
`0`. The module also defines the query-free IND-CCA adversary with two random oracles that
returns a fixed bit.

## Main definitions

* `toyPKE` — the identity scheme `Scheme Unit Unit Bool Bool Unit`
* `constAdv` — the IND-CCA adversary with two random oracles that asks no query and
  returns `b`

## Main results

* `toyPKE_failProb` — the decryption-failure probability of `toyPKE` is `0`
* `toyPKE_corrWorst` — `toyPKE.corrWorst = 0`
* `toyPKE_corrErr` — `toyPKE.corrErr = 0`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KEM.FOToyPKE

open CatCrypt.Crypto CatCrypt.Crypto.PKE.Games CatCrypt.Crypto.KEM.Games
open scoped ENNReal

/-- The identity public-key encryption scheme on `Bool`: the key pair is `((), ())`,
encryption returns the message and decryption returns the ciphertext. -/
noncomputable def toyPKE : Scheme Unit Unit Bool Bool Unit where
  keygen := PMF.pure ((), ())
  enc _ m _ := m
  dec _ c := some c

/-- Decryption of `toyPKE` never fails. -/
theorem toyPKE_failProb (pk : Unit) (sk : Unit) (m : Bool) :
    toyPKE.failProb pk sk m = 0 := by
  simp [Scheme.failProb, toyPKE]

/-- The correctness error of `toyPKE` is `0`. -/
theorem toyPKE_corrWorst : toyPKE.corrWorst = 0 := by
  simp [Scheme.corrWorst, toyPKE_failProb]

/-- The uniform-message decryption-failure probability of `toyPKE` is `0`. -/
theorem toyPKE_corrErr : toyPKE.corrErr = 0 := by
  simp [PKE.Games.Scheme.corrErr, toyPKE_failProb]

/-- The IND-CCA adversary with two random oracles that asks no query and returns `b`. -/
def constAdv {PK K C DG HG DH HH : Type} (b : Bool) :
    ROM2INDCCAAdversary PK K C DG HG DH HH 0 0 where
  run _ _ _ := .ret b
  isQueryBoundRO _ _ _ := trivial
  isQueryBoundD _ _ _ := trivial

end CatCrypt.Crypto.KEM.FOToyPKE
