/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DeriveCost

/-!
# Derived cost of the induction principle on `Fin`

The cost `Fin.induction.go.timedCost` of the recursive worker of `Fin.induction`, derived by
`derive_cost`. `derive_timed`, `derive_reduction` and `derive_csimp` derive the cost of a
recursive callee on demand when none is registered, and two modules that both derive it declare
the same constants, so that a module importing both fails. A module whose derivation calls
`Fin.induction` imports this one and reuses the registered cost.
-/

@[expose] public section

set_option autoImplicit false

derive_cost Fin.induction.go
