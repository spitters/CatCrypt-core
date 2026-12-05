/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Defs
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of defining equations on the FDH fixture

`simplify` with the defining equation `invf(k, y) = hash(k, y)` unfolds `invf` in the signing
oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.DefsTest

open CatCrypt.GameLang.SyntaxTest

/-- `invf(k, y) = hash(k, y)`, valid at the fixture, which interprets every function symbol of
result type `dom` by the same constant. -/
noncomputable def invfDef : Rule fdhSig :=
  Rule.ofDef FdhFn.invf [100, 101] (.app FdhFn.hash [.var 100 [], .var 101 []]) fun _ => rfl

/-- The signing oracle with `invf` unfolded. -/
noncomputable def fdhOSu : Body fdhSig (ImpSig.empty fdhSig) :=
  .ret [.app FdhFn.hash [.var 4 [], .app FdhFn.hash [.var 0 [], .var 5 [.idx 1]]]] 2

/-- The FDH game with `invf` unfolded in the signing oracle. -/
noncomputable def fdhGameU : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOSu))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))]

/-- Unfolding `invf` by its defining equation. -/
example : simplify (SigDefs.ruleSet [invfDef]) {} fdhGame = some fdhGameU := by decide

end CatCrypt.GameLang.DefsTest
