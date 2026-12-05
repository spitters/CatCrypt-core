/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.InlineSeq
public import CatCryptCore.GameLang.Pass.InlineTest

/-!
# Tests of `Pkg.toGame` after `inline`

The package of `InlineTest` has the one import `h`. Inlining `h(a) := f(a)` leaves no imported
operation, and the inlined package retyped as a game has the hash oracle
`y <- f(x); return(y)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.InlineSeqTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.InlineTest

/-- The imports of `oneImp` without its one operation have no operation. -/
instance : IsEmpty (oneImp.erase ()).Op :=
  @ImpSig.isEmpty_erase _ oneImp (inferInstanceAs (Subsingleton Unit)) ()

/-- The game `y <- f(x); return(y)` of the hash oracle. -/
noncomputable def inlinedGame : Game fdhSig fdhIface where
  init := []
  cells := []
  oracles := .decl FdhOrcName.hash [(1, FdhTy.dom)]
    (.assign 5 (.app FdhFn.f [.var 1 []]) (.ret [.var 5 []] 1))
  sites := []

/-- `inline` followed by `Pkg.toGame` gives the game of the inlined hash oracle. -/
example : (inline () hSide (callPkg false)).map (Pkg.toGame (Imp := oneImp.erase ())) =
    some inlinedGame := by
  decide

end CatCrypt.GameLang.InlineSeqTest
