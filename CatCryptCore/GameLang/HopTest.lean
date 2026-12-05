/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.AutoGameLang
public import CatCryptCore.GameLang.Pass.SwapTest
public import CatCryptCore.GameLang.Pass.EraseTest
public import CatCryptCore.GameLang.Pass.NormalizeTest
public import CatCryptCore.GameLang.Pass.EventTest

/-!
# Tests of `gamelang_hop` on the FDH fixture

One hop per pass family, each closed by `gamelang_hop` and by `catcrypt_auto`: `swap []` and
`lazify 9` (free, no hypothesis), `moveDown [9]` (free), `removeAssign 4` and `moveDownE [9]`
(sized, under the argument bounds of the encoding), `exactHop` between two games with the same
normal form, and the erasure of the call-local variable `9` of the forgery test. Scripts of two
passes closed by `gamelang_hops`: `lazify 9; moveUp 9` with bound `0`, without and with the
intermediate game named; `insertEvent forge; swap []` with the probability of `forge` as bound;
and `swap []; removeAssign 4` under the argument bound of the intermediate game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.HopTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.SwapTest CatCrypt.GameLang.ExactTest
open CatCrypt.GameLang.NormalizeTest CatCrypt.GameLang.EventTest CatCrypt.Crypto.UCTransparent

variable (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)

/-- `swap []` on key generation. -/
example : Realizes (fdhGame.game ρ enc).sys ((fdhGameG fdhOgenSw).game ρ enc).sys
    fun _ _ => 0 := by
  gamelang_hop

/-- `lazify 9` on key generation. -/
example : Realizes ((fdhGameG fdhOgenEager).game ρ enc).sys
    ((fdhGameG fdhOgenLazy).game ρ enc).sys fun _ _ => 0 := by
  gamelang_hop

/-- `moveDown [9]` on the forgery test. -/
example : Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOTX').game ρ enc).sys
    fun _ _ => 0 := by
  gamelang_hop

/-- `removeAssign 4` on the initial game. -/
example (h₁ : enc.ArgsSized fdhGame) (h₂ : enc.ArgsSized fdhGameNoSk) :
    Realizes (fdhGame.game ρ enc).sys (fdhGameNoSk.game ρ enc).sys fun _ _ => 0 := by
  gamelang_hop

/-- `moveDownE [9]` on the forgery test. -/
example (h₁ : enc.ArgsSized (fdhGameT fdhOTX)) (h₂ : enc.ArgsSized (fdhGameT fdhOT)) :
    Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOT).game ρ enc).sys
      fun _ _ => 0 := by
  gamelang_hop

/-- `exactHop` between two games with the same normal form. -/
example (hA : enc.ArgsSized fdhGameA) (hB : enc.ArgsSized fdhGameB) :
    Realizes (fdhGameA.game ρ enc).sys (fdhGameB.game ρ enc).sys fun _ _ => 0 := by
  gamelang_hop

/-- The erasure of `9` at the end of each call. -/
example (h₁ : enc.ArgsSized (fdhGameT fdhOTX)) :
    Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOTX).gameE ρ enc [9]).sys
      fun _ _ => 0 := by
  gamelang_hop

/-- `swap []` through `catcrypt_auto`. -/
example : Realizes (fdhGame.game ρ enc).sys ((fdhGameG fdhOgenSw).game ρ enc).sys
    fun _ _ => 0 := by
  catcrypt_auto

/-- `lazify 9` through `catcrypt_auto`. -/
example : Realizes ((fdhGameG fdhOgenEager).game ρ enc).sys
    ((fdhGameG fdhOgenLazy).game ρ enc).sys fun _ _ => 0 := by
  catcrypt_auto

/-- `moveDown [9]` through `catcrypt_auto`. -/
example : Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOTX').game ρ enc).sys
    fun _ _ => 0 := by
  catcrypt_auto

/-- `removeAssign 4` through `catcrypt_auto`. -/
example (h₁ : enc.ArgsSized fdhGame) (h₂ : enc.ArgsSized fdhGameNoSk) :
    Realizes (fdhGame.game ρ enc).sys (fdhGameNoSk.game ρ enc).sys fun _ _ => 0 := by
  catcrypt_auto

/-- `moveDownE [9]` through `catcrypt_auto`. -/
example (h₁ : enc.ArgsSized (fdhGameT fdhOTX)) (h₂ : enc.ArgsSized (fdhGameT fdhOT)) :
    Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOT).game ρ enc).sys
      fun _ _ => 0 := by
  catcrypt_auto

/-- `exactHop` through `catcrypt_auto`. -/
example (hA : enc.ArgsSized fdhGameA) (hB : enc.ArgsSized fdhGameB) :
    Realizes (fdhGameA.game ρ enc).sys (fdhGameB.game ρ enc).sys fun _ _ => 0 := by
  catcrypt_auto

/-- The erasure of `9` through `catcrypt_auto`. -/
example (h₁ : enc.ArgsSized (fdhGameT fdhOTX)) :
    Realizes ((fdhGameT fdhOTX).game ρ enc).sys ((fdhGameT fdhOTX).gameE ρ enc [9]).sys
      fun _ _ => 0 := by
  catcrypt_auto

/-! ## Scripts of passes -/

/-- `lazify 9; moveUp 9` with bound `0`. -/
example : Realizes ((fdhGameG fdhOgenEager).game ρ enc).sys
    ((fdhGameG fdhOgenEager).game ρ enc).sys fun _ _ => 0 := by
  gamelang_hops [.lazify 9, .moveUp 9]

/-- `lazify 9; moveUp 9` with the intermediate game named. -/
example : Realizes ((fdhGameG fdhOgenEager).game ρ enc).sys
    ((fdhGameG fdhOgenEager).game ρ enc).sys fun _ _ => 0 := by
  gamelang_hops [.lazify 9 ⇒ fdhGameG fdhOgenLazy, .moveUp 9]

/-- The FDH game with the key generation body `g` and the forgery test `t`. -/
noncomputable def fdhGameGT (g t : Body fdhSig (ImpSig.empty fdhSig)) :
    Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] g)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] t))]

/-- The inserted test `m' = s` on the two arguments of the forgery test. -/
noncomputable def fdhCArgs : Exp fdhSig := .app FdhFn.eq [.var 6 [], .var 7 []]

/-- The forgery test with `if m' = s then event_abort forge` before its `find`. -/
noncomputable def fdhOTEArgs : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.ite fdhCArgs (.abort FdhEvName.forge)
      (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil)
      (.abort FdhEvName.forge)))
    .yield

/-- `insertEvent forge; swap []`, with the probability of `forge` in the intermediate game as
bound. -/
example : Realizes (fdhGame.game ρ enc).sys ((fdhGameGT fdhOgenSw fdhOTEArgs).game ρ enc).sys
    fun _ Z => prBad ((fdhGameT fdhOTEArgs).game ρ enc).sys
      (((fdhGameT fdhOTEArgs).game ρ enc).evBad (enc.ev FdhEvName.forge [])) Z := by
  gamelang_hops [.insertEvent FdhEvName.forge fdhCArgs (some 1) [1] [0] ⇒ fdhGameT fdhOTEArgs,
    .swap []]

/-- `swap []; removeAssign 4`, under the argument bound of the intermediate game. -/
example (h : enc.ArgsSized (fdhGameG fdhOgenSw)) :
    Realizes (fdhGame.game ρ enc).sys (fdhGameNoSk.game ρ enc).sys fun _ _ => 0 := by
  gamelang_hops [.swap [] ⇒ fdhGameG fdhOgenSw, .removeAssign 4]

end CatCrypt.GameLang.HopTest
