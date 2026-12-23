/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Relational.Approx

/-!
# Averages across a graded sub-coupling

A sub-coupling at grade `ε` whose support respects a relation `S` compares two averages: a
weight bounded by `1` on the left that exceeds the right weight by at most `δ` on related pairs
has an average at most `ε + δ` above the right average. `weighted_le_of_subcoupling` of
`CatCryptCore.Relational.Approx` is the case `S = Eq`, `δ = 0`.

## Main results

* `SubCoupling.average_le_of_satisfies` — the comparison of averages for any relation `S`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Prob

namespace SubCoupling

/-- A sub-coupling at grade `ε` whose support respects `S` transports a weight `v₁` bounded
by `1` that exceeds `v₂` by at most `δ` on `S`-related pairs: the `d₁`-average of `v₁`
exceeds the `d₂`-average of `v₂` by at most `ε + δ`. -/
theorem average_le_of_satisfies {ι κ : Type} {d₁ : SDistr ι} {d₂ : SDistr κ}
    {ε δ : ℝ≥0∞} {S : ι → κ → Prop} (c : SubCoupling d₁ d₂ ε) (hsat : c.satisfies S)
    (v₁ : ι → ℝ≥0∞) (v₂ : κ → ℝ≥0∞) (hv : ∀ i, v₁ i ≤ 1)
    (hS : ∀ i j, S i j → v₁ i ≤ v₂ j + δ) :
    (∑' i, d₁ (some i) * v₁ i) ≤ (∑' j, d₂ (some j) * v₂ j) + (ε + δ) := by
  have hsplit : ∀ i, d₁ (some i) * v₁ i =
      (d₁ (some i) - ∑' j, c.joint (some (i, j))) * v₁ i +
      (∑' j, c.joint (some (i, j))) * v₁ i := fun i => by
    rw [← add_mul, tsub_add_cancel_of_le (c.left_le i)]
  have hdef : (∑' i, (d₁ (some i) - ∑' j, c.joint (some (i, j))) * v₁ i) ≤ ε := by
    refine le_trans (tsum_le_tsum fun i => ?_) c.left_deficit
    simpa using mul_le_mul' (le_refl (d₁ (some i) - ∑' j, c.joint (some (i, j)))) (hv i)
  have hmass : (∑' i, ∑' j, c.joint (some (i, j))) ≤ 1 := by
    rw [← tsum_prod]
    exact (tsum_comp_le_tsum_of_injective (Option.some_injective _) _).trans (PMF.tsum_coe _).le
  have hswap : (∑' i, ∑' j, c.joint (some (i, j)) * (v₂ j + δ)) =
      (∑' j, (∑' i, c.joint (some (i, j))) * v₂ j) +
        (∑' i, ∑' j, c.joint (some (i, j))) * δ := by
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_right]
  have hcore : (∑' i, (∑' j, c.joint (some (i, j))) * v₁ i) ≤
      (∑' j, d₂ (some j) * v₂ j) + δ := by
    calc (∑' i, (∑' j, c.joint (some (i, j))) * v₁ i)
        = ∑' i, ∑' j, c.joint (some (i, j)) * v₁ i :=
          tsum_congr fun _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, ∑' j, c.joint (some (i, j)) * (v₂ j + δ) := by
          refine tsum_le_tsum fun i => tsum_le_tsum fun j => ?_
          by_cases h0 : c.joint (some (i, j)) = 0
          · simp [h0]
          · exact mul_le_mul' le_rfl (hS i j (hsat i j h0))
      _ = _ := hswap
      _ ≤ (∑' j, d₂ (some j) * v₂ j) + δ := by
          refine add_le_add (tsum_le_tsum fun j => mul_le_mul' (c.right_le j) le_rfl) ?_
          simpa using mul_le_mul' hmass (le_refl δ)
  calc (∑' i, d₁ (some i) * v₁ i)
      = (∑' i, (d₁ (some i) - ∑' j, c.joint (some (i, j))) * v₁ i) +
        ∑' i, (∑' j, c.joint (some (i, j))) * v₁ i := by
        rw [← tsum_add]
        exact tsum_congr hsplit
    _ ≤ ε + ((∑' j, d₂ (some j) * v₂ j) + δ) := add_le_add hdef hcore
    _ = (∑' j, d₂ (some j) * v₂ j) + (ε + δ) := by
        rw [add_comm ε, add_assoc, add_comm δ]

end SubCoupling

end CatCrypt.Prob

end
