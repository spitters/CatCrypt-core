/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Consensus.FinalityUpdated

/-!
# A witness of Δ-updatedness of Casper FFG

The headline `finality_updated` applied to the instance `Examples.updated_nonvacuous`: one
honest validator of unit stake whose chain at phase `j` is `[j, …, 0]`, epochs of one slot,
chain-growth window `1`, common prefix parameter `0`, delay `1`, `GST = 0`, empty history, start
from the genesis checkpoint at slot `3`, rounds at the slots `3 + 2 r`, and horizon `4`. The
headline is evaluated at phase `4` for the validator `0`.

## Main definitions

None.

## Main results

* `finality_updated_witness` — `finality_updated` at this instance, phase `4` and validator `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCryptCore.Consensus.Finality

open FFG Examples

/-- **`finality_updated` at the one-validator instance `updated_nonvacuous 4`**, at phase `4`
and validator `0`: the validator has received votes finalizing an epoch-boundary checkpoint `c`
of its chain `[4, …, 0]` with `4 ≤ c.epoch + (3 + 2 + 1 - e₀)`, `e₀` the liveness epoch of the
empty history. -/
theorem finality_updated_witness :
    ∃ c : Checkpoint ℕ, Finalized lineTree oneStake (seenI 4 0) c ∧
      IsCheckpointOf id 1 (lineX.chain 4 0) c ∧
      id 4 ≤ c.epoch * 1 +
        (3 + 2 * 1 + 1 - livenessEpoch (∅ : Finset (Vote (Fin 1) ℕ))
          (genesisCheckpoint lineTree) * 1) :=
  finality_updated (updated_nonvacuous 4) (p := 0) trivial le_rfl le_rfl

end CatCryptCore.Consensus.Finality
