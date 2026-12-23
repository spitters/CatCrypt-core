/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.PrfS
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Squirrel.CryptoRule.Games.PRFTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of the PRF rule over cells

The costed form of `SqProtoS.prfRedS`, the reduction `prfRawAdv` of the PRF equivalence applied
to the reduction of an environment against the simulator `prfSimS`, derived by the existing
tactic. The derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not
complete is recorded as a time-certificate exception and adds no declaration. No module imports
this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

time_cert_try derive_reduction SqProtoS.prfRedS

end CatCrypt.Crypto.SquirrelLogic
