/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Cap
public import CatCryptCore.Crypto.UCTransparentMultiTimed
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveSimulator
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the channel-capability simulator

The costed form of the stateless hybrid simulator `chanSim` of `Cap.lean`, its erasure theorem
and its time theorem, from the step theorems of its two steps (`derive_reduction`,
`derive_time_bound`, `derive_hybrid_time`). No module imports this file.

## Main results

* `chanSim.timed`, `chanSim.erase_timed`, `chanSim.timeBound_timed`: the costed simulator, its
  erasure and the time bound of its steps
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

derive_reduction chanSim
derive_time_bound chanSim.pre.tree
derive_time_bound chanSim.post.tree
derive_hybrid_time chanSim

end CatCrypt.SecureSynthesis
