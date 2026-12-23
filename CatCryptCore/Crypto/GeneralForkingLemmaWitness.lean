/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.GeneralForkingLemma

/-!
# Witness of the general forking lemma

`qFork_success_ge` bounds the indexed fork success probability below by
`acc²/q - acc/|R|`. The theorem here applies it to the adversary with `q = 1` over the challenge
space `Bool` whose commitment and output are `()` and whose every output is accepted. Its
acceptance probability is `1`, so the bound is `1 - 1/2 = 1/2`.

## Main results

* `qAcceptProb_unitQAdversary` — the adversary is accepted with probability `1`
* `qFork_success_ge_witness` — the indexed fork of the adversary succeeds with probability at
  least `1/2`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GeneralForkingLemma

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.ForkingLemma

open scoped ENNReal

/-- The q-query adversary with `q = 1` on input `()` over the challenge space `Bool` whose
commitment is `()` and whose output is the index `0` with `()`. -/
noncomputable def unitQAdversary : QForkableAdversary Unit Unit Bool Unit 1 where
  coins _ := SPComp.pure ()
  respond _ _ _ := (0, ())

/-- The adversary `unitQAdversary` is accepted with probability `1` by the predicate that
accepts every output. -/
theorem qAcceptProb_unitQAdversary : qAcceptProb unitQAdversary () (fun _ => true) = 1 := by
  simp [qAcceptProb, unitQAdversary, prTrue_pure_bool]

/-- `qFork_success_ge` at `unitQAdversary`, `q = 1` and the predicate that accepts every
output: the indexed fork succeeds with probability at least `1 - 1/2 = 1/2`, a positive bound. -/
theorem qFork_success_ge_witness :
    (1 / 2 : ℝ≥0∞) ≤ qForkSuccProb unitQAdversary () (fun _ => true) ∧ (0 : ℝ≥0∞) < 1 / 2 := by
  have h := qFork_success_ge unitQAdversary () (fun _ => true) Nat.one_pos
  rw [qAcceptProb_unitQAdversary] at h
  refine ⟨le_trans ?_ h, by simp⟩
  simp [ENNReal.one_sub_inv_two]

end CatCrypt.Crypto.GeneralForkingLemma
