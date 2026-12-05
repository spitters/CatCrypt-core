/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Event
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of `insertEvent` on the FDH fixture

CryptoVerif's `insert_event forge` in the forgery test of the FDH game: before the `find` over
the signed messages, `if m' = pk then event_abort forge else find ...`. The pass returns the game
with the inserted test, refuses a path that leads nowhere and a test reading the variable the
soundness proof records in, and its soundness theorem applies to the result.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.EventTest

open CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The inserted test `m' = pk`. -/
noncomputable def fdhC : Exp fdhSig := .app FdhFn.eq [.var 6 [], .var 3 []]

/-- The forgery test with `if m' = pk then event_abort forge` before its `find`. -/
noncomputable def fdhOTE : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.ite fdhC (.abort FdhEvName.forge)
      (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil)
      (.abort FdhEvName.forge)))
    .yield

/-- The variable recorded by the soundness proof is one above the variables of the game. -/
example : fdhGame.freshVar = 9 := by decide

/-- `insert_event forge` at the `find` of the forgery test (site `1`, second oracle, path `[0]`)
gives the game with the inserted test. -/
example : insertEvent FdhEvName.forge fdhC (some 1) [1] [0] fdhGame = some (fdhGameT fdhOTE) := by
  decide

/-- `insertEvent` refuses a path that leads nowhere. -/
example : insertEvent FdhEvName.forge fdhC (some 1) [1] [5] fdhGame = none := by decide

/-- `insertEvent` refuses a test that reads the recorded variable. -/
example : insertEvent FdhEvName.forge (.var 9 []) (some 1) [1] [0] fdhGame = none := by decide

/-- The soundness theorem at the inserted game: the distance is at most the probability of
`forge` in the game with the inserted test. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Realizes (fdhGame.game ρ enc).sys ((fdhGameT fdhOTE).game ρ enc).sys fun _ Z =>
      prBad ((fdhGameT fdhOTE).game ρ enc).sys
        (((fdhGameT fdhOTE).game ρ enc).evBad (enc.ev FdhEvName.forge [])) Z :=
  insertEvent_sound ρ enc FdhEvName.forge fdhC (some 1) [1] [0] (by decide)

end CatCrypt.GameLang.EventTest
