/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Success
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the event bound of games without an event

The FDH game of the fixture executes the event `forge` in its forgery test. The game with the
oracles for the hash, key generation and signing and without the forgery test does not execute
`forge`, and the event bound `0` holds for it at every encoding.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SuccessTest

open CatCrypt.Crypto.CryptoVerifLogic CatCrypt.GameLang.SyntaxTest

/-- The FDH game executes `forge`. -/
example : fdhGame.hasEvent FdhEvName.forge = true := by decide

/-- The FDH game without its forgery test: the oracles for the hash and key generation, and
signing at the site of the return of key generation. -/
noncomputable def toyGame : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))]

/-- The game without the forgery test does not execute `forge`. -/
example : toyGame.hasEvent FdhEvName.forge = false := by decide

/-- The game without the forgery test executes the event of the interface with probability `0`. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    CvEventBound (toyGame.game ρ enc) () fun _ _ => 0 :=
  Pkg.eventBound_of_not_hasEvent ρ enc toyGame (e₀ := FdhEvName.forge) (by decide)
    fun e _ _ => by cases e; rfl

end CatCrypt.GameLang.SuccessTest
