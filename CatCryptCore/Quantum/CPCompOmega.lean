/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.CPCompMonad
public import CatCryptCore.Quantum.QSysCat

/-!
# The completely positive instruments as an ω-cpo-enriched monad

The completely positive instruments `CPComp d` with Selinger's order are a monad enriched over
pointed ω-cpos (`CPComp.instOmegaMonad`), by the enrichment of the subinstruments at the
register `Fin d` (`instOmegaMonadSubInstrument`).

## Main results

* `CPComp.instOmegaMonad`: the ω-cpo enrichment of the monad `CPComp d`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Crypto.Elgot

noncomputable section

namespace CatCrypt.Quantum

namespace CPComp

variable {d : ℕ}

/-- The completely positive instruments with Selinger's order are enriched over pointed ω-cpos:
the enrichment `instOmegaMonadSubInstrument` of subinstruments at the register `Fin d`, over the
monad structure of `CPComp d`. -/
instance instOmegaMonad : OmegaMonad (CPComp d) := instOmegaMonadSubInstrument

end CPComp

end CatCrypt.Quantum
