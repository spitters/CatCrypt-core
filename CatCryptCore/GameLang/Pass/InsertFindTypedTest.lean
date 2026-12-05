/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.InsertFindTyped
public import CatCryptCore.GameLang.Pass.InsertFindTest

/-!
# Tests of `insertFind_wellTyped`

The FDH game of `ExactTest` with the `find` over the signed messages inserted before the forgery
test (`InsertFindTest.t_insertFind`) is well typed under the types of the game with the insertion,
which give the index variable `9` the index type.

## Main results

* `t_qSigned_wellTyped` — the branch condition of the inserted `find` is well typed.
* `t_insertFind_wellTyped` — the game with the inserted `find` is well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.InsertFindTypedTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.GameLang.InsertFindTest

/-- The types of the FDH game with the inserted `find`. -/
noncomputable def insTys : TyEnv fdhSig := (fdhGameT (insFind qSigned fdhOT)).tyEnv

/-- The FDH game is well typed under the types of the game with the inserted `find`. -/
theorem t_fdhGameT_wellTyped : (fdhGameT fdhOT).WellTyped insTys :=
  (Pkg.typeCheck_iff _ _).mp (by decide)

/-- **The branch condition of the inserted `find` is well typed.** -/
theorem t_qSigned_wellTyped : qSigned.WellTyped insTys :=
  FindQ.wellTyped_of_ofQuery (k := (.yield : Body fdhSig (ImpSig.empty fdhSig))) (rt := none)
    qSigned ((Branches.typeCheck_iff _ _ _).mp (by decide))

/-- **Test of `insertFind_wellTyped`.** The game with the inserted `find` is well typed. -/
theorem t_insertFind_wellTyped : (fdhGameT (insFind qSigned fdhOT)).WellTyped insTys :=
  insertFind_wellTyped t_insertFind t_fdhGameT_wellTyped t_qSigned_wellTyped

end CatCrypt.GameLang.InsertFindTypedTest
