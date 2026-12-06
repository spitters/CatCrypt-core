/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCStandard
public import CatCryptCore.Crypto.UCTransparentMultiTimed
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveSimulator
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Running time of the simulator that reads the shared heap

The time certificate of the simulator `heapSim` of `UCStandard.lean`: its costed form by
`derive_reduction`, the time of its steps by `derive_time_bound` and the time theorem by
`derive_hybrid_time`.
The derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete
is recorded as a time-certificate exception. No module imports this file.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

time_cert_try derive_reduction heapSim

time_cert_try derive_time_bound heapSim.start.tree

time_cert_try derive_time_bound heapSim.resume.tree

time_cert_try derive_time_bound heapSim.finish.tree

time_cert_try derive_hybrid_time heapSim

end CatCrypt.Crypto.UCTransparent
