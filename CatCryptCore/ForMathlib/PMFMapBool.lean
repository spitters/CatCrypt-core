/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The union bound for Boolean observations of a distribution

Mathlib candidate about `PMF.map` into `Bool`.

## Main results

* `PMF.map_apply_true_le_add` — if, on the support of `p`, the observation `f` is `true` only where
  `g₁` or `g₂` is, then the probability that `f` is `true` is at most the sum of the probabilities
  that `g₁` and `g₂` are. It is the union bound `MeasureTheory.measure_union_le` read through
  `PMF.toOuterMeasure_map_apply` at the events `{x | g x = true}`, stated for maps into `Bool` as
  game proofs use them. It belongs in
  `Mathlib/Probability/ProbabilityMassFunction/Constructions.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace PMF

/-- **Union bound for Boolean observations.** If on the support of `p` the observation `f` is
`true` only where `g₁` or `g₂` is `true`, the probability of `f = true` is at most the sum of the
probabilities of `g₁ = true` and `g₂ = true`. -/
theorem map_apply_true_le_add {Z : Type*} (p : PMF Z) (f g₁ g₂ : Z → Bool)
    (h : ∀ x ∈ p.support, f x = true → g₁ x = true ∨ g₂ x = true) :
    (p.map f) true ≤ (p.map g₁) true + (p.map g₂) true := by
  simp only [PMF.map_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hs : x ∈ p.support := (PMF.mem_support_iff p x).2 hx
    by_cases hf : f x = true
    · rcases h x hs hf with h1 | h1 <;> simp [hf, h1]
    · simp only [Bool.not_eq_true] at hf
      simp [hf]

end PMF
