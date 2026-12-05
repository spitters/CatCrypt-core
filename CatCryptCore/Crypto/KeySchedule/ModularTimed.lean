/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Modular
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the simulators of a key-derivation graph

The costed forms of the simulator of the hub `hubSim` and of the simulator `ksSim` of
`Modular.lean`, derived by `derive_reduction`. Each derivation is wrapped in `time_cert_try`,
so that a derivation the tactic does not complete is recorded as a time-certificate exception
and adds no declaration.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

time_cert_try derive_reduction hubSim

time_cert_try derive_reduction ksSim

end CatCrypt.Crypto.KeySchedule
