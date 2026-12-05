/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DeriveCost

/-!
# Derived costs of the natural-number arithmetic

The costs `Nat.add.timedCost`, `Nat.mul.timedCost` and `Nat.pow.timedCost` of the recursive
definitions of addition, multiplication and power on `ℕ`, derived by `derive_cost` from their
structural recursion on the second argument. `derive_timed`, `derive_reduction` and
`derive_csimp` derive the cost of a recursive callee on demand when none is registered, and two
modules that both derive it declare the same constants, so that a module importing both fails.
A module whose derivation calls these functions imports this one and reuses the registered costs.
-/

@[expose] public section

set_option autoImplicit false

derive_cost Nat.add
derive_cost Nat.mul
derive_cost Nat.pow
