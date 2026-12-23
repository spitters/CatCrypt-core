/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.ODHUsers

/-!
# Tests of the PRF-ODH game with many users

The reduction to a user keeps the call bound of the adversary, and with no users the advantage of
the multi-user game is `0`.

## Main results

* `t_odhUserRed_queryBound` — the reduction to a user asks at most as many queries as the
  adversary.
* `t_odhUsers_zero` — with no users the advantage is `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ODHUsersTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic CatCrypt.GameLang.Lib
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a)
  (hcb : d.c ≠ d.b)

/-- The reduction to the user `u` asks at most as many queries as the adversary. -/
theorem t_odhUserRed_queryBound (q n u : ℕ)
    (B : OracleAdv (Fin n × (odhRawIface (N := N) (F := F)).Q) (odhRawIface (N := N) (F := F)).A
      Bool) (hq : B.IsQueryBound q) :
    (odhUserRed d hab hca hcb q n u B).IsQueryBound q :=
  isQueryBound_sessReduction _ _ u (isQueryBound_embedQ hq)

/-- With no users the advantage of the multi-user game is `0`. -/
theorem t_odhUsers_zero (q : ℕ)
    (B : OracleAdv (Fin 0 × (odhRawIface (N := N) (F := F)).Q) (odhRawIface (N := N) (F := F)).A
      Bool) :
    KeyedGame.advantage (instL (odhUser d hab hca hcb true q) (odhUser d hab hca hcb false q) 0)
      (instR (odhUser d hab hca hcb true q) (odhUser d hab hca hcb false q) 0) B = 0 :=
  le_antisymm ((advantage_inst_le _ _ 0 B).trans (by simp)) zero_le

end CatCrypt.GameLang.ODHUsersTest
