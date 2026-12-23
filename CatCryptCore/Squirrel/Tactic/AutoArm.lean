/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.AutoDispatchExt
public import CatCryptCore.Squirrel.Tactic.SqCrypto
public import CatCryptCore.Squirrel.Tactic.Registry
public import CatCryptCore.Squirrel.Tactic.SqHist

/-!
# The `catcrypt_auto` arms of SquirrelLogic

Shapes of the direct stage of `catcrypt_auto` (`CatCryptCore.Tactics.AutoDispatchCore`): the
goals `Indist P.sys Q.sys ε`, with the arm `sq_crypto`: the `crypto` rule at the equivalence of
the bound, with the simulator of the bound or the translation of `#(P; Q)` and the deduction
lemmas registered in `CatCrypt.Crypto.SquirrelLogic.Tactic.Registry`, which closes the goal when
`sq_crypto` leaves no goal; and the history goals over the reachable histories of a protocol with
cells, with the arm `sq_hist` (`CatCrypt.Crypto.SquirrelLogic.Tactic.SqHist`): dependencies of an
executed entry, executed prefixes, constancy of a cell and order constraints.

| Shape | Detected head | Arms, in order |
|---|---|---|
| SquirrelLogic equivalence | `Indist (SqProto.sys _) _ _` | `sq_crypto` |
| SquirrelLogic history | mentions `DependsOn`, `histBefore`, `Entry` or `storeOf` | `sq_hist` |

The registrations are active where this module is imported; the dispatcher's registry is
extensible from a dependent module, so the arm lives beside the tactic it runs.
-/

public section

catcrypt_auto_shape "SquirrelLogic equivalence" direct priority 60 :=
  any [arg CatCrypt.Crypto.UCTransparent.Realizes/7 at 4 (app CatCrypt.Crypto.SquirrelLogic.SqProto.sys),
    arg CatCrypt.Crypto.UCTransparent.Indist/7 at 4 (app CatCrypt.Crypto.SquirrelLogic.SqProto.sys)]

catcrypt_auto_arm "SquirrelLogic equivalence" order 10 := "sq_crypto"

catcrypt_auto_shape "SquirrelLogic history" direct priority 55 :=
  mentions [CatCrypt.Crypto.SquirrelLogic.SqProtoS.DependsOn,
    CatCrypt.Crypto.SquirrelLogic.histBefore, CatCrypt.Crypto.SquirrelLogic.Entry.exec,
    CatCrypt.Crypto.SquirrelLogic.Entry.mk, CatCrypt.Crypto.SquirrelLogic.SqProtoS.storeOf]

catcrypt_auto_arm "SquirrelLogic history" order 10 := "sq_hist"
