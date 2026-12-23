/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A weighted sum of bounds by finite weighted sums

## Main results

* `tsum_mul_le_sum_mul`: if at every `x` of nonzero weight `p x` the value `v x` is at most a
  finite weighted sum of a main term and a rest term, then the `p`-weighted sum of the values is
  at most the finite weighted sum of the `p`-weighted main terms plus the `p`-weighted sum of
  the weighted rest terms.

## Search words

tsum, weighted sum, expectation, finite sum, ENNReal, pointwise bound, average of bounds
-/

public section

open scoped ENNReal

/-- A weighted sum of bounds: if at every `x` of nonzero weight `p x` the value `v x` is at most a
finite weighted sum of main and rest terms, then the `p`-weighted sum of the values is at most
the finite weighted sum of the `p`-weighted main terms plus the `p`-weighted sum of the weighted
rest terms. -/
theorem tsum_mul_le_sum_mul {κ ι : Type} [Fintype ι] (p v : κ → ℝ≥0∞) (wt : ι → ℝ≥0∞)
    (ab bb : κ → ι → ℝ≥0∞)
    (h : ∀ x, p x ≠ 0 → v x ≤ ∑ i, wt i * (ab x i + bb x i)) :
    ∑' x, p x * v x ≤ ∑ i, wt i * ∑' x, p x * ab x i + ∑' x, p x * ∑ i, wt i * bb x i := by
  have hmul : ∀ x : κ, p x * ∑ i, wt i * (ab x i + bb x i) =
      (∑ i, wt i * (p x * ab x i)) + p x * ∑ i, wt i * bb x i := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hstep : ∀ x : κ, p x * v x ≤
      (∑ i, wt i * (p x * ab x i)) + p x * ∑ i, wt i * bb x i := by
    intro x
    by_cases h0 : p x = 0
    · simp only [h0, zero_mul, zero_le]
    · exact le_trans (mul_le_mul' le_rfl (h x h0)) (le_of_eq (hmul x))
  have hex : ∑' x : κ, (∑ i, wt i * (p x * ab x i)) = ∑ i, wt i * ∑' x : κ, p x * ab x i := by
    rw [Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
    exact Finset.sum_congr rfl fun i _ => by rw [← ENNReal.tsum_mul_left]
  calc ∑' x, p x * v x
      ≤ ∑' x : κ, ((∑ i, wt i * (p x * ab x i)) + p x * ∑ i, wt i * bb x i) :=
        tsum_le_tsum hstep
    _ = (∑' x : κ, ∑ i, wt i * (p x * ab x i)) + ∑' x : κ, p x * ∑ i, wt i * bb x i :=
        tsum_add
    _ = _ := by rw [hex]
