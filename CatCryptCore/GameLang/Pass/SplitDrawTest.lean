/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SplitDraw
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of `splitDraw`

On the FDH fixture of the syntax tests, with the hash oracle under the replication index `iH`
drawing a value `9` of the domain type in its body: the draw split into the draws of a key `10`
and a domain value `11` followed by `9 <- hash(10[iH], 11[iH])`, and two refusals, at components
that the game mentions and at components of the wrong number.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SplitDrawTest

open CatCrypt.GameLang.SyntaxTest

/-- The hash oracle drawing `9` in its body: `OH(x) := 9 <-R dom; return(hash(hk, 9[iH]))`. -/
noncomputable def fdhOHDraw : Body fdhSig (ImpSig.empty fdhSig) :=
  .sample 9 FdhTy.dom (.ret [.app FdhFn.hash [.var 0 [], .var 9 [.idx 0]]] 0)

/-- The hash oracle with the draw split:
`OH(x) := 10 <-R key; 11 <-R dom; 9 <- hash(10[iH], 11[iH]); return(hash(hk, 9[iH]))`. -/
noncomputable def fdhOHSplit : Body fdhSig (ImpSig.empty fdhSig) :=
  .sample 10 FdhTy.key <| .sample 11 FdhTy.dom <|
  .assign 9 (.app FdhFn.hash [.var 10 [.idx 0], .var 11 [.idx 0]]) <|
  .ret [.app FdhFn.hash [.var 0 [], .var 9 [.idx 0]]] 0

/-- The FDH game with the hash oracle `h` under the replication index `iH`. -/
noncomputable def fdhGameH (h : Body fdhSig (ImpSig.empty fdhSig)) : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] h))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))]

/-- The only declaration mentioning `9` is under the replication index `iH`. -/
example : (fdhGameH fdhOHDraw).drawIdx 9 = [[0]] := by decide +kernel

/-- The draw of `9` under the replication is split into the draws of `10` and `11`. -/
example : splitDrawWith FdhTy.dom [FdhTy.key, FdhTy.dom] FdhFn.hash 9 [10, 11]
    (fdhGameH fdhOHDraw) = some (fdhGameH fdhOHSplit) := by
  decide +kernel

/-- The pass refuses components that the game mentions (`0` is the hash key). -/
example : splitDrawWith FdhTy.dom [FdhTy.key, FdhTy.dom] FdhFn.hash 9 [0, 11]
    (fdhGameH fdhOHDraw) = none := by
  decide +kernel

/-- The pass refuses a number of components other than the number of component types. -/
example : splitDrawWith FdhTy.dom [FdhTy.key, FdhTy.dom] FdhFn.hash 9 [10]
    (fdhGameH fdhOHDraw) = none := by
  decide +kernel

end CatCrypt.GameLang.SplitDrawTest
