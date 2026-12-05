/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Sim
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the certificate checker

`checkSim` accepts a game over the FDH signature and the game with a drawn variable replaced by a
fresh one, with the certificate exchanging the two variables; it refuses a certificate whose map
is no involution and a game with a `find`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SimTest

open CatCrypt.GameLang.SyntaxTest

/-- A game with one oracle `O() := z <-R dom; h <- hash(hk, z); return(h)`, the draw stored in the
variable `z`. -/
noncomputable def hashGame (z : Var) : Game fdhSig fdhIface where
  init := [(0, FdhTy.key)]
  cells := []
  oracles := .decl FdhOrcName.gen []
    (.sample z FdhTy.dom (.assign 3 (.app FdhFn.hash [.var 0 [], .var z []]) (.ret [.var 3 []] 1)))
  sites := []

/-- The certificate exchanging the variables `9` and `11` is accepted. -/
example : checkSim ⟨[(9, 11), (11, 9)]⟩ (hashGame 9) (hashGame 11) = true := by decide

/-- A certificate whose map is no involution is refused. -/
example : checkSim ⟨[(9, 11)]⟩ (hashGame 9) (hashGame 11) = false := by decide

/-- A certificate that moves a draw of the first activation is refused. -/
example : checkSim ⟨[(0, 12), (12, 0)]⟩ (hashGame 9) (hashGame 9) = false := by decide

/-- The FDH game has a `find`, which the checker refuses. -/
example : checkSim ⟨[]⟩ fdhGame fdhGame = false := by decide

end CatCrypt.GameLang.SimTest
