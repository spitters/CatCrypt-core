/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Commitment.PlainModelImpossibility
public import CatCryptCore.Crypto.OT.PlainModelOTImpossibility

/-!
# A witness for the plain-model commitment impossibility

`no_plain_model_uc_commitment` assumes a correct, perfectly binding plain-model commitment
(Canetti and Fischlin, CRYPTO 2001, "Universally Composable Commitments"). The commitment
induced by the one-message oblivious transfer `exampleOT` satisfies both hypotheses at
`Val = Bool`, so the impossibility applies to it: every straight-line simulator with finite
coins leaves a statistical distance of at least `1/2`.

## Main definitions

None; the scheme is `inducedCommitment exampleOT`.

## Main results

* `no_uc_inducedCommitment_exampleOT`: for every `ε < 1/2`, no simulator brings the real and
  the ideal experiment within distance `ε`.
* `sdist_inducedCommitment_exampleOT_ge`: the distance is at least `1/2` for every simulator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Commitment.PlainModelImpossibility

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.OT.PlainModelOTImpossibility
open scoped ENNReal

/-- No straight-line simulator with finite coins brings the two experiments of the commitment
    induced by `exampleOT` within statistical distance `ε < 1/2`. -/
theorem no_uc_inducedCommitment_exampleOT (ε : ℝ≥0∞) (hε : ε < 2⁻¹) :
    ¬ ∃ S : PlainSimulator Bool (Bool × Bool) (Bool × Unit),
        sdist (fun _ : Unit => realGame (inducedCommitment exampleOT))
          (fun _ : Unit => idealGame (inducedCommitment exampleOT) S) ≤ ε :=
  no_plain_model_uc_commitment (inducedCommitment exampleOT)
    (induced_correct exampleOT exampleOT_correct) (induced_binding exampleOT) ε
    (by simpa only [Fintype.card_bool, Nat.cast_ofNat, ENNReal.one_sub_inv_two] using hε)

/-- The real and the ideal experiment of the commitment induced by `exampleOT` are at
    statistical distance at least `1/2`, for every simulator. -/
theorem sdist_inducedCommitment_exampleOT_ge
    (S : PlainSimulator Bool (Bool × Bool) (Bool × Unit)) :
    (2⁻¹ : ℝ≥0∞) ≤
      sdist (fun _ : Unit => realGame (inducedCommitment exampleOT))
        (fun _ : Unit => idealGame (inducedCommitment exampleOT) S) := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat, ENNReal.one_sub_inv_two] using
    sdist_real_ideal_ge (inducedCommitment exampleOT)
      (induced_correct exampleOT exampleOT_correct) (induced_binding exampleOT) S

end CatCrypt.Crypto.Commitment.PlainModelImpossibility
