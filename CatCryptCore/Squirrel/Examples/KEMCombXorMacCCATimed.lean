/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.KEMCombXorMacCCA
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic

/-!
# Time certificate of the one-time-pad simulator of the XOR-then-MAC CCA combiner

The costed form of `xorSimC`, the simulator of the XOR step in the CCA proof of the combiner,
derived by the existing tactic. The derivation is wrapped in `time_cert_try`, so that a derivation
the tactic does not complete is recorded as a time-certificate exception and adds no declaration.
No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMacCCA

time_cert_try derive_timed xorSimC

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMacCCA
