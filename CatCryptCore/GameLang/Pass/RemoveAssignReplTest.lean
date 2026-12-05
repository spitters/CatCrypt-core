/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.RemoveAssignRepl
public import CatCryptCore.GameLang.SiteReplTest

/-!
# Tests of `removeAssign` across a site under replication

The HPKE-shaped game of `SiteReplTest` (test T4): `Ogen[i]` draws `r[i]` and defines
`sk <- skgen(r[i])`, and the signing oracle of the site that `Ogen[i]` makes available reads
`sk[i]`. Core `removeAssign 4` refuses it (`t_mk_removeAssign_refused`); `removeAssignRepl 4`
substitutes `skgen(r[i])` for the read `sk[i]` and removes the definition.

## Main results

* `t_mk_removeAssignRepl` — the pass succeeds on the game, with the expected game.
* `t_mk_removeAssignRepl_sound` — the game and its transform are indistinguishable with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.RemoveAssignReplTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.SiteReplTest

/-- `Ogen()` without the definition of `sk`. -/
noncomputable def mkOgenRm : Body fdhSig (ImpSig.empty fdhSig) :=
  .sample 2 FdhTy.seed <|
  .assign 3 (.app FdhFn.pkgen [.var 2 [.idx 2]]) <|
  .ret [.var 3 [.idx 2]] 1

/-- `OS(m)` with `skgen(r[i])` for `sk[i]`. -/
noncomputable def mkOSRm : Body fdhSig (ImpSig.empty fdhSig) :=
  .ret [.app FdhFn.invf [.app FdhFn.skgen [.var 2 [.idx 2]],
    .app FdhFn.hash [.var 0 [], .var 5 [.idx 2, .idx 1]]]] 2

/-- The game after `removeAssignRepl 4`. -/
noncomputable def mkGameRm : Game fdhSig fdhIface where
  init := [(0, FdhTy.key)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.repl 2 2 (.decl FdhOrcName.gen [] mkOgenRm))
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] mkOSRm))
    (.repl 3 3 (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] .yield)))]

/-- **Test T4 of `removeAssign` across a site.** `removeAssignRepl` of `sk` succeeds on the game
with key generation under a replication, with `skgen(r[i])` read in the site. -/
theorem t_mk_removeAssignRepl : removeAssignRepl 4 mkGame = some mkGameRm := by
  decide

/-- **Soundness at the test game.** -/
theorem t_mk_removeAssignRepl_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (henc : enc.ArgsSized mkGame) :
    Realizes (mkGame.game ρ enc).sys (mkGameRm.game ρ enc).sys fun _ _ => 0 :=
  removeAssignRepl_sound ρ enc 4 (mkGame.wfB_sound t_mk_wfB) henc
    (Pkg.denArrKept_of_arrNil ρ enc (mkGame.wfB_sound t_mk_wfB) henc (by decide))
    t_mk_removeAssignRepl

end CatCrypt.GameLang.RemoveAssignReplTest
