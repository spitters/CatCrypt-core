/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.Instrument

/-!
# Hop chains on weighted averages

A chain of `n` hops between weighted averages `∑ t, μ t * G i t`, `i : Fin (n + 1)`: the gap
of the averages at the ends is at most the sum of the gaps of the averages at the hops outside
a set `P`, plus the average of the pointwise gaps at the hops in `P`.

## Main results

* `absDiff_wavg_le`: the gap of two weighted averages is at most the average of the gaps.
* `absDiff_le_sum_fin`: the gap between the ends of a chain is at most the sum of the gaps of
  its hops.
* `absDiff_avg_chain_le`: the chain bound on weighted averages, with the hops of `P` bounded
  pointwise.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Quantum

/-- The gap of two weighted averages is at most the weighted average of the gaps. -/
theorem absDiff_wavg_le {α : Type} [Fintype α] (μ f g : α → ℝ≥0∞) :
    absDiff (∑ t, μ t * f t) (∑ t, μ t * g t) ≤ ∑ t, μ t * absDiff (f t) (g t) := by
  have h : ∀ t, f t ≤ g t + absDiff (f t) (g t) ∧ g t ≤ f t + absDiff (f t) (g t) :=
    fun t => absDiff_le_iff.mp le_rfl
  rw [absDiff_le_iff, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact ⟨Finset.sum_le_sum fun t _ => by gcongr; exact (h t).1,
    Finset.sum_le_sum fun t _ => by gcongr; exact (h t).2⟩

/-- The gap between the ends of a chain `f 0, …, f n` is at most the sum of the gaps of its
hops. -/
theorem absDiff_le_sum_fin {n : ℕ} (f : Fin (n + 1) → ℝ≥0∞) :
    absDiff (f 0) (f (Fin.last n)) ≤ ∑ i : Fin n, absDiff (f i.castSucc) (f i.succ) := by
  induction n with
  | zero => simp [absDiff_self]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    refine (absDiff_triangle _ (f (Fin.last n).castSucc) _).trans (add_le_add ?_ le_rfl)
    exact ih fun i => f i.castSucc

/-- **A chain of `n` hops on weighted averages.** For functions `G 0, …, G n` and a set `P`
of hops, the gap of the averages of `G 0` and `G n` is at most the gaps of the averages at
the hops outside `P` plus the average of the pointwise gaps at the hops in `P`. -/
theorem absDiff_avg_chain_le {α : Type} [Fintype α] (μ : α → ℝ≥0∞) {n : ℕ}
    (G : Fin (n + 1) → α → ℝ≥0∞) (P : Finset (Fin n)) :
    absDiff (∑ t, μ t * G 0 t) (∑ t, μ t * G (Fin.last n) t) ≤
      ∑ i ∈ Pᶜ, absDiff (∑ t, μ t * G i.castSucc t) (∑ t, μ t * G i.succ t) +
        ∑ t, μ t * ∑ i ∈ P, absDiff (G i.castSucc t) (G i.succ t) := by
  refine (absDiff_le_sum_fin fun i => ∑ t, μ t * G i t).trans ?_
  rw [← Finset.sum_compl_add_sum P]
  gcongr
  calc _ ≤ ∑ i ∈ P, ∑ t, μ t * absDiff (G i.castSucc t) (G i.succ t) :=
        Finset.sum_le_sum fun i _ => absDiff_wavg_le _ _ _
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm

end CatCrypt.Quantum

end
