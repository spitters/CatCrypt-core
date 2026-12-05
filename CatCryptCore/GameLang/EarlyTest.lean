/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Early
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the early-sampling fragment

The initial FDH game of `CatCrypt.GameLang.SyntaxTest` is in the fragment: its draws are the
hash key and the seed of its first activation. A game whose hash oracle draws its result is
refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.EarlyTest

open CatCrypt.GameLang.SyntaxTest

/-- The initial FDH game is in the early-sampling fragment. -/
example : fdhGame.EarlyB = true := by decide

/-- The FDH game whose hash oracle draws its result: `OH(x) := y <-R dom; return(y)`. -/
noncomputable def fdhLazyHash : Game fdhSig fdhIface :=
  { fdhGame with
    oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)]
        (.sample 9 FdhTy.dom (.ret [.var 9 []] 0))))
      (.decl FdhOrcName.gen [] fdhOgen) }

/-- A game whose oracle body draws is refused. -/
example : fdhLazyHash.EarlyB = false := by decide

end CatCrypt.GameLang.EarlyTest
