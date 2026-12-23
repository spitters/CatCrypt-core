/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.Steps
public meta import CatCryptCore.Squirrel.Tactic.Steps
public import CatCryptCore.Squirrel.Tactic.AutoArm

/-!
# `sq_auto`: the closing step of a SquirrelLogic proof

`sq_auto` is the combination that Squirrel's closing `auto` corresponds to on a goal of this
development: reflexivity of an equivalence, the side-condition closer, the crypto rule
`sq_crypto`, and expansion of the macros of a local implication followed by `grind`.

## Main results

* `sq_auto` — the tactic.
-/

public section

/-- `sq_auto`: closes a goal by `sq_refl`, `sq_side`, `sq_crypto` or by introducing the
hypotheses, expanding the macros of the logic and `grind`; fails when none closes it. -/
macro "sq_auto" : tactic =>
  `(tactic| first
    | sq_refl
    | (sq_side; done)
    | sq_crypto
    | (intros; sq_expand; grind))
