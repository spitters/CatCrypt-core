/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of the passes through erased games on the FDH fixture

`moveDownE` of the binder `X <- hash(hk, m')` of the forgery test, which `moveDown` moves into
both branches of its `if` and `dropDead` removes from both, since neither reads `X`; `saRename`
of `X` in the else branch of the test after `moveDown`, as CryptoVerif's `SArename` splits a
variable defined in two branches; the check of call-local variables at the index variables of a
`find`; and refused cases.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.EraseTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- `moveDownE [X]` on the test with the binder `X` before its `if` gives the initial test. -/
example : moveDownE [9] (fdhGameT fdhOTX) = some (fdhGameT fdhOT) := by decide

/-- The forgery test with `X` defined in its then branch and `X' = 10` defined in its else
branch. -/
noncomputable def fdhOTX'' : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []])
      (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil) (.abort FdhEvName.forge)))
    (.assign 10 (.app FdhFn.hash [.var 0 [], .var 6 []]) .yield)

/-- `saRename` of `X` at the else branch (path `[1]`) of the test. -/
example : saRename 9 [([1], 10)] (fdhGameT fdhOTX') = some (fdhGameT fdhOTX'') := by decide

/-- `saRename` refuses a definition followed by a `find`, which `Body.ren` does not rename. -/
example : saRename 9 [([0], 10)] (fdhGameT fdhOTX') = none := by decide

/-- The check of call-local variables admits the index variable `8` of a `find` read in the
condition of its branch. -/
example : Body.locB [8] [] [] fdhOTX'' = true := by decide

/-- The check of call-local variables refuses the index variable `8` of a `find` read in its else
body, where the `find` has not defined it. -/
example : Body.locB [8] [] []
    (.find (.cons [(8, 1)] [] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]]) .yield .nil)
      (.ret [.var 8 []] 0) : Body fdhSig (ImpSig.empty fdhSig)) = false := by decide

/-- `dropDead` refuses `sk`, which the signing oracle reads. -/
example : dropDead [4] fdhGame = none := by decide

end CatCrypt.GameLang.EraseTest
