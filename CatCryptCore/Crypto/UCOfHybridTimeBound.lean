/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCSimulatorCostPotComp
import CatCryptCore.Tactics.DeriveTimeBound

/-!
# Time bounds of the one-call hybrid as a multi-call hybrid

The time theorems of the three steps of `MultiHybrid.ofHybrid`, derived once by
`derive_time_bound`, so that the simulators built from one-call hybrids share them.

## Main results

* `MultiHybrid.ofHybrid.start.tree.timeBound_timed`,
  `MultiHybrid.ofHybrid.resume.tree.timeBound_timed`,
  `MultiHybrid.ofHybrid.finish.tree.timeBound_timed`: the derived time theorems.
-/

@[expose] public section

set_option autoImplicit false

derive_time_bound CatCrypt.Crypto.UCTransparent.MultiHybrid.ofHybrid.start.tree
derive_time_bound CatCrypt.Crypto.UCTransparent.MultiHybrid.ofHybrid.resume.tree
derive_time_bound CatCrypt.Crypto.UCTransparent.MultiHybrid.ofHybrid.finish.tree
