/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EventView
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the environments of the event view

The costed forms of the environments `hideEnv`, `openEnv` and `queryEnv` and of the game
`CvGame.keepEvents`, derived by the existing tactic. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

time_cert_try derive_reduction hideEnv
time_cert_try derive_reduction openEnv
time_cert_try derive_reduction queryEnv
time_cert_try derive_reduction CvGame.keepEvents

end CatCrypt.Crypto.CryptoVerifLogic
