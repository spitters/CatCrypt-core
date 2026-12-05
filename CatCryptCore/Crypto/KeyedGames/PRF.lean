/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.GameLang.RandomFunction

/-!
# The PRF games as keyed games

* `prfKeyedGame`, `rfKeyedGame` — the PRF games of `CatCryptCore.Crypto.PRPPRFSwitching` as
  keyed oracle games (`advantage_prfKeyedGame`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.PRPPRF
open scoped ENNReal

section Games

variable {K D R : Type} [Fintype K] [Nonempty K] [DecidableEq D] [Fintype R] [Nonempty R]

/-- The real PRF game of `F` as a keyed oracle game: a uniform key `k` and the oracle `F k`. -/
noncomputable abbrev prfKeyedGame (F : K → D → R) : KeyedGame D R where
  Key := K
  State := Unit
  keyDist := PMF.uniformFintype K
  oracle k := keyedOracle F k
  init := ()

variable (D R) in
/-- The random-function game as a keyed oracle game: no key, and the lazily sampled random
function `rfOracle` from the empty table. -/
noncomputable abbrev rfKeyedGame : KeyedGame D R where
  Key := Unit
  State := List (D × R)
  keyDist := PMF.pure ()
  oracle _ := rfOracle
  init := []

/-- The advantage between the PRF games as keyed games is the PRF advantage. -/
theorem advantage_prfKeyedGame (F : K → D → R) (B : OracleAdv D R Bool) :
    KeyedGame.advantage (prfKeyedGame F) (rfKeyedGame D R) B = PRF_q_Advantage F B := by
  simp only [KeyedGame.advantage, KeyedGame.accept, PRF_q_Advantage, Advantage, realGame,
    rfGame, prTrue_liftPMF, prfKeyedGame, rfKeyedGame, PMF.pure_bind, absDiff]

end Games

end CatCrypt.Crypto.SquirrelLogic
