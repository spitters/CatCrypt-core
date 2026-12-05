/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Swap
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of `swap`, `moveUp` and `lazify` on the FDH fixture

`swap []` exchanges the two assignments `pk <- pkgen(r)` and `sk <- skgen(r)` of key generation;
`lazify` moves a draw at the start of key generation down to the `return`, and `moveUp` moves it
back; refused cases of the three passes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SwapTest

open CatCrypt.GameLang.SyntaxTest

/-- The FDH game with the key generation body `g`. -/
noncomputable def fdhGameG (g : Body fdhSig (ImpSig.empty fdhSig)) : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] g)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))]

/-- `Ogen() := sk <- skgen(r); pk <- pkgen(r); return(pk)`. -/
noncomputable def fdhOgenSw : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 4 (.app FdhFn.skgen [.var 2 []]) <|
  .assign 3 (.app FdhFn.pkgen [.var 2 []]) <|
  .ret [.var 3 []] 1

/-- `swap []` exchanges the two assignments of key generation. -/
example : swap [] fdhGame = some (fdhGameG fdhOgenSw) := by decide

/-- `swap` refuses a path that leads to no exchangeable pair. -/
example : swap [0, 0] fdhGame = none := by decide

/-- Key generation with a draw `z <-R dom` (`z = 9`) at its start. -/
noncomputable def fdhOgenEager : Body fdhSig (ImpSig.empty fdhSig) :=
  .sample 9 FdhTy.dom <|
  .assign 3 (.app FdhFn.pkgen [.var 2 []]) <|
  .assign 4 (.app FdhFn.skgen [.var 2 []]) <|
  .ret [.var 3 []] 1

/-- Key generation with the draw of `z` before the `return`. -/
noncomputable def fdhOgenLazy : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 3 (.app FdhFn.pkgen [.var 2 []]) <|
  .assign 4 (.app FdhFn.skgen [.var 2 []]) <|
  .sample 9 FdhTy.dom <|
  .ret [.var 3 []] 1

/-- `lazify 9` moves the draw of `z` down to the `return`. -/
example : lazify 9 (fdhGameG fdhOgenEager) = some (fdhGameG fdhOgenLazy) := by decide

/-- `moveUp 9` moves the draw of `z` back to the start. -/
example : moveUp 9 (fdhGameG fdhOgenLazy) = some (fdhGameG fdhOgenEager) := by decide

/-- `moveUp` refuses a variable without a draw. -/
example : moveUp 4 fdhGame = none := by decide

/-- `lazify` refuses a variable without a draw. -/
example : lazify 4 fdhGame = none := by decide

end CatCrypt.GameLang.SwapTest
