/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SUCtoUC
public import CatCryptCore.Crypto.UCTransparentMultiTimed
public import CatCryptCore.Crypto.UCOfHybridTimeBound
public import CatCryptCore.Tactics.DeriveSimulator
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Running time of the simulator of the absorbing hybrid

The time certificate of the simulator `absorbSim` of `SUCtoUC.lean`, derived by
`derive_simulator`.
The derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete
is recorded as a time-certificate exception. No module imports this file.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.SUC

time_cert_try derive_simulator absorbSim

end CatCrypt.Crypto.Choreography.SUC
