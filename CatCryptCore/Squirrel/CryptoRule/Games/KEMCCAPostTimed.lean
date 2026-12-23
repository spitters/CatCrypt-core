/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCCAPost
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic

/-!
# Time certificate of the simulator of the post-processed KEM IND-CCA hybrid

The costed form of `kcpSim`, the simulator of a step of the hybrid over the sessions, derived by
the existing tactic. The derivation is wrapped in `time_cert_try`, so that a derivation the
tactic does not complete is recorded as a time-certificate exception and adds no declaration.
No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

time_cert_try derive_timed kcpSim

end CatCrypt.Crypto.SquirrelLogic
