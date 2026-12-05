/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Exact
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the exact passes on the FDH fixture

`removeAssign` on the secret key `sk` of the initial FDH game (CryptoVerif's
`remove_assign binder sk`), `moveDown` of a binder `X <- hash(hk, m')` of the forgery test into
the branches of its `if`, and refused cases of both passes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ExactTest

open CatCrypt.GameLang.SyntaxTest

/-- `OS(m) := return(invf(skgen(r), hash(hk, m[iS])))`: the signing oracle with `sk` replaced by
its definition. -/
noncomputable def fdhOS' : Body fdhSig (ImpSig.empty fdhSig) :=
  .ret [.app FdhFn.invf [.app FdhFn.skgen [.var 2 []],
    .app FdhFn.hash [.var 0 [], .var 5 [.idx 1]]]] 2

/-- `Ogen() := pk <- pkgen(r); return(pk)`: key generation without the definition of `sk`. -/
noncomputable def fdhOgen' : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 3 (.app FdhFn.pkgen [.var 2 []]) <| .ret [.var 3 []] 1

/-- The FDH game after `remove_assign binder sk`. -/
noncomputable def fdhGameNoSk : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen')
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS'))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))]

/-- `remove_assign binder sk` succeeds and gives the game without `sk`. -/
example : removeAssign 4 fdhGame = some fdhGameNoSk := by decide

/-- `removeAssign` refuses an argument, which has no definition `x <- M`. -/
example : removeAssign 5 fdhGame = none := by decide

/-- The forgery test with the binder `X <- hash(hk, m')` (`X = 9`) before its `if`. -/
noncomputable def fdhOTX : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) fdhOT

/-- The forgery test with the binder moved into both branches of its `if`. -/
noncomputable def fdhOTX' : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []])
      (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil) (.abort FdhEvName.forge)))
    (.assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) .yield)

/-- The FDH game with the forgery test `t`. -/
noncomputable def fdhGameT (t : Body fdhSig (ImpSig.empty fdhSig)) : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] t))]

/-- `move binder X` succeeds and moves `X` into both branches of the test. -/
example : moveDown [9] (fdhGameT fdhOTX) = some (fdhGameT fdhOTX') := by decide

/-- `moveDown` refuses when no binder of the listed variables precedes an `if`. -/
example : moveDown [9] fdhGame = none := by decide

end CatCrypt.GameLang.ExactTest
