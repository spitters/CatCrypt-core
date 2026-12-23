/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.XDijkstra.XErrMonad

/-!
# A concrete instance of `ErrM.sound`

## Main results

* `ErrM.sound_witness`: the one-step program `ErrM.pure 0` never fails. Its triple and its grade
  bound at `b := 0` give that every value of nonzero weight is `0` and that the failure weight is
  at most `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.XDijkstra

open scoped ENNReal

attribute [local instance] XAssertion.preorder XExceptConds.preorder XAssertion.coreSep

/-- Instance of `ErrM.sound` at `ErrM.pure 0` with `P := True`, `Q := (· = 0)` and `b := 0`. -/
theorem ErrM.sound_witness :
    (∀ a, (ErrM.pure (0 : ℕ)).dist (some a) ≠ 0 → a = 0) ∧
      (ErrM.pure (0 : ℕ)).dist none ≤ 0 :=
  ErrM.sound (ErrM.pure (0 : ℕ)) (P := True) (Q := fun a => a = 0) (b := 0)
    (by xmvcgen!; exact le_rfl) (by xmvcgen!; exact le_rfl) trivial

end CatCrypt.XDijkstra
