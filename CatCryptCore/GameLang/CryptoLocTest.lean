/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoLoc
public import CatCryptCore.GameLang.CryptoTest

/-!
# Tests of `cryptoLoc`

The equivalence and context of `CryptoTest`, at a game that draws the key of the left side at
the head of its oracle instead of at the first activation.

```
lazy game:  O'(y₅) := k₀ <-R key; z₆ <- f(k₀, y₅); return z₆
```

## Main results

* `tGameLazy`, `t_matchEager`, `tLoc`, `t_cryptoLoc`, `t_cryptoLoc_sound` — the game, the proposed
  eagerization, the step and its soundness.
* `tGameArg`, `t_cryptoLoc_arg` — a game whose drawn key is also the argument of its oracle,
  refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoLocTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.CryptoTest

/-- The game drawing the key `0` at the head of its oracle. -/
def tGameLazy : Game tSig tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.sample 0 TTy.key (.assign 6 (.app TFn.f [.var 0 [], .var 5 []]) (.ret [.var 6 []] 0)))
  sites := []

/-- The matcher proposes moving the one draw at the head of the oracle. -/
theorem t_matchEager : (matchEager tEquiv tGameLazy).head = 1 := by decide

/-- The placement of the test: one draw moved, no cell removed. -/
def tLoc : LocSpec := { eager := { head := 1 }, drop := [] }

/-- **Test of `cryptoLoc`.** The step accepts the lazy game and returns the game with the right
side. -/
theorem t_cryptoLoc : cryptoLoc tEquiv tCtx tLoc tGameLazy = some tGame' := by decide

/-- **Test of `cryptoLoc_sound`.** -/
theorem t_cryptoLoc_sound (ρ : ParamVal) :
    Realizes (tGameLazy.game ρ tEnc).sys (tGame'.game ρ tEnc).sys
      (cryptoBound ρ tEnc tEquiv tCtx) :=
  cryptoLoc_sound ρ tEnc (fun _ _ _ _ _ => rfl) t_cryptoLoc

/-- A game whose drawn key `0` is also the argument variable of its oracle. -/
def tGameArg : Game tSig tIface where
  init := []
  cells := []
  oracles := .decl () [(0, TTy.key)]
    (.sample 0 TTy.key (.assign 6 (.app TFn.f [.var 0 [], .var 0 []]) (.ret [.var 6 []] 0)))
  sites := []

/-- **Negative test.** The eagerization refuses a draw of an argument variable. -/
theorem t_cryptoLoc_arg : cryptoLoc tEquiv tCtx tLoc tGameArg = none := by decide

end CatCrypt.GameLang.CryptoLocTest
