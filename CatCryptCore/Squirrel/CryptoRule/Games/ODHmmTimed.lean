/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.ODHmm
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveTimed

/-!
# Time certificates of the reductions of the mmPRF-ODH game

The costed forms of `mmPrfOdhRed`, the reduction from the oracle game of the mmPRF-ODH
equivalence to the mmPRF-ODH game, and of `snToMmRed`, the adversary of the mmPRF-ODH game that
runs an snPRF-ODH adversary, derived by the existing tactic. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open OracleAdv.Timed

time_cert_try derive_timed mmPrfOdhRed

time_cert_try derive_timed snToMmRed

end CatCrypt.Crypto.SquirrelLogic
