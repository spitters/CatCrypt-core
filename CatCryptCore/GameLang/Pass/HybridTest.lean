/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Hybrid
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the hybrid over a replication index on the FDH fixture

`hybridIntro` on the hash oracle `OH` of the initial FDH game, replicated `foreach iH <= qH`:
the instances with `iH` below the parameter `9` answer `yield`, the others run `OH`. The ends of
the hybrid at a valuation with two hash instances (`qH = 2`, parameter `9` at `0` and at `2`),
and a refused introduction at an index that no `foreach` of the oracle binds.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.HybridTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.Crypto.UCTransparent

/-- The FDH game with the hash oracle `hybrid iH 9 yield OH`. -/
noncomputable def fdhGameHyb : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] (.hybrid 0 9 .yield fdhOH)))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))]

/-- The hybrid introduction at the body of `OH` succeeds. -/
theorem hybridIntro_fdh : hybridIntro none [0, 0] 0 0 9 .yield fdhGame = some fdhGameHyb := by
  decide

/-- The hybrid introduction at the index `1`, which no `foreach` of `OH` binds, is refused. -/
example : hybridIntro none [0, 0] 1 0 9 .yield fdhGame = none := by decide

/-- The valuation with two hash instances and the hybrid parameter at `j`. -/
def ρTwo (j : ℕ) : ParamVal := Function.update (fun _ => 2) 9 j

/-- At the parameter `0`, the hybrid game realizes the FDH game with bound `0`. -/
example (enc : ExportEnc fdhSig fdhIface) :
    Realizes (fdhGameHyb.game (ρTwo 0) enc).sys (fdhGame.game (ρTwo 0) enc).sys
      fun _ _ => 0 :=
  (hybrid_ends enc hybridIntro_fdh).1 _ (by simp [ρTwo])

/-- At the parameter `2`, the number of hash instances, the hybrid game realizes the FDH game
with `OH` answering `yield`, with bound `0`. -/
example (enc : ExportEnc fdhSig fdhIface) :
    Realizes (fdhGameHyb.game (ρTwo 2) enc).sys
      ((fdhGame.replace none [0, 0] .yield).game (ρTwo 2) enc).sys fun _ _ => 0 :=
  (hybrid_ends enc hybridIntro_fdh).2 _ (by simp [ρTwo])

end CatCrypt.GameLang.HybridTest
