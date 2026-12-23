/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.ODHUsers
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction to one user of the PRF-ODH game with many users

The costed form of `odhUserRed`, the session reduction of the hybrid over the users, which runs
the users other than the one it targets itself and forwards the calls of that user (an instance of
`KeyedGame.sessReduction` at the embedded adversary), derived by the existing tactic. The
derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is
recorded as a time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction odhUserRed

end CatCrypt.GameLang.Lib
