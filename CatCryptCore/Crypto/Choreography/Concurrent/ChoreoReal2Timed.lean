/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoReal2
public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoIdealCosts
public import CatCryptCore.Crypto.UCTransparentMultiTimed
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Tactics.AutoTime.Basic
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength

/-!
# Running time of the simulator of the asynchronous real system

The costed form of the simulator `asyncSim` of `ChoreoReal2.lean`, derived by
`derive_reduction`, with its erasure theorem `asyncSim.erase_timed`, the time bounds of its
`start`, `resume` and `finish` steps (`derive_time_bound` on their `treeHat` trees). The bound
of `start` depends on the residual statement and the queues of the costed state, and those of
`resume` and `finish` on the length of the answer of the subroutine. No module imports this
file.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core
open CatCrypt.Crypto.UCTransparent (MultiHybrid)

derive_reduction asyncSim
derive_time_bound asyncSim.start.treeHat
derive_time_bound asyncSim.resume.treeHat
derive_time_bound asyncSim.finish.treeHat

end CatCrypt.SecureSynthesis
