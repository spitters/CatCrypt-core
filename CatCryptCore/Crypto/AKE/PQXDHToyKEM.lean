/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KEM.Games

/-!
# The one-point KEM

The key encapsulation mechanism on the one-point type: every key, shared value and
encapsulation is `()`, and decapsulation always returns `()`. Its correctness error is `0`.
It instantiates the KEM parameter of the PQXDH headlines in their witnesses.

## Main definitions

* `toyKEM` — the one-point KEM.

## Main results

* `toyKEM_corrErr` — the correctness error of `toyKEM` is `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.PQXDHToyKEM

open CatCrypt.Crypto.KEM.Games (Scheme)
open scoped ENNReal

/-- **The one-point KEM**: key generation, encapsulation and decapsulation return `()`. -/
noncomputable def toyKEM : Scheme Unit Unit Unit Unit where
  keygen := PMF.pure ((), ())
  encaps _ := PMF.pure ((), ())
  decaps _ _ := some ()

/-- The correctness error of the one-point KEM is `0`. -/
theorem toyKEM_corrErr : toyKEM.corrErr = 0 := by
  simp [Scheme.corrErr, toyKEM]

end CatCrypt.Crypto.AKE.PQXDHToyKEM
