/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# A lower bound on a weighted sum from a split of an error budget

Mathlib candidate. Given weights `w` of total mass at most one, values `M` with
`1 - ε₂ c ≤ M c` wherever `w c ≠ 0`, and a budget `ε` that pays for the weighted errors
`∑ w c * ε₂ c` and for the missing mass `1 - ∑ w c`, the weighted sum `∑ w c * M c` is at
least `1 - ε`. This is the step of total adequacy arguments for error-credit program logics.

## Main results

* `ENNReal.one_sub_le_tsum_mul_of_split` — the lower bound above; it belongs in
  `Mathlib/Topology/Instances/ENNReal/Lemmas.lean`, beside `ENNReal.tsum_sub`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace ENNReal

/-- If the budget `ε` pays for the weighted errors `ε₂` of the successors and for the missing
mass, and every successor of positive weight has value at least `1 - ε₂ c`, the weighted sum of
the values is at least `1 - ε`. -/
theorem one_sub_le_tsum_mul_of_split {α : Type} (w M : α → ℝ≥0∞) (ε₂ : α → ℝ≥0) (ε : ℝ≥0)
    (hsum : ∑' c, w c * (ε₂ c : ℝ≥0∞) + (1 - ∑' c, w c) ≤ ε)
    (hc : ∀ c, w c ≠ 0 → 1 - (ε₂ c : ℝ≥0∞) ≤ M c) :
    1 - (ε : ℝ≥0∞) ≤ ∑' c, w c * M c := by
  have hA : ∑' c, w c * (1 - (ε₂ c : ℝ≥0∞)) ≤ ∑' c, w c * M c := by
    refine tsum_le_tsum fun c => ?_
    by_cases hw : w c = 0
    · simp [hw]
    · exact mul_le_mul_right (hc c hw) _
  have hS : ∑' c, w c ≤ ∑' c, w c * (1 - (ε₂ c : ℝ≥0∞)) + ∑' c, w c * (ε₂ c : ℝ≥0∞) := by
    rw [← tsum_add]
    refine tsum_le_tsum fun c => ?_
    rw [← mul_add]
    exact le_mul_of_one_le_right' le_tsub_add
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ ∑' c, w c + (1 - ∑' c, w c) := le_add_tsub
    _ ≤ ∑' c, w c * (1 - (ε₂ c : ℝ≥0∞)) + ∑' c, w c * (ε₂ c : ℝ≥0∞) + (1 - ∑' c, w c) := by
        gcongr
    _ ≤ ∑' c, w c * M c + ε := by
        rw [add_assoc]
        gcongr

end ENNReal
