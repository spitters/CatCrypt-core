/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Consensus.FinalityExamples

/-!
# Witness of FFG agreement

`ffg_agreement` applied to the concrete trace of `FinalityExamples`.

## Main results

* `Examples.ffg_agreement_witness`: the FFG finalization of `ffgTrace` satisfies agreement.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCryptCore.Consensus.Finality

open FFG FFG.Examples

namespace Examples

/-- `ffg_agreement` at `ffgTrace`: every party sees only the votes `honestVotes`, whose
slashable stake is below a third of the total stake. -/
theorem ffg_agreement_witness :
    Agreement forkTree ffgTrace (ffgFinalization forkTree unitStake ffgSeen) := by
  have hS : 3 * stake unitStake (slashable honestVotes) < totalStake unitStake := by
    rw [honestVotes_slashable]; decide
  exact ffg_agreement (votes := honestVotes) ffgTrace (fun _ _ => subset_rfl) hS

end Examples

end CatCryptCore.Consensus.Finality
