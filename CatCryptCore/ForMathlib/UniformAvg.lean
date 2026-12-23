/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniform averages over finite types in `ℝ≥0∞`

The average of a function `X → ℝ≥0∞` over the uniform distribution on a finite type, with its
behaviour on constants, products, equivalences and functions on `Fin (k + 1)`.

## Main definitions

* `uniformAvg X g`: the average of `g` over the uniform distribution on `X`.

## Main results

* `uniformAvg_const`, `uniformAvg_prod`, `uniformAvg_comm`, `uniformAvg_equiv`,
  `uniformAvg_fin_succ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.ForMathlib


/-- The average of `g` over the uniform distribution on a finite type. -/
def uniformAvg (X : Type) [Fintype X] (g : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x : X, (Fintype.card X : ℝ≥0∞)⁻¹ * g x

/-- The uniform average of a constant over a nonempty type is the constant. -/
theorem uniformAvg_const (X : Type) [Fintype X] [Nonempty X] (c : ℝ≥0∞) :
    uniformAvg X (fun _ => c) = c := by
  simp only [uniformAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

/-- The uniform average over a product is the iterated average. -/
theorem uniformAvg_prod (X Y : Type) [Fintype X] [Fintype Y] (g : X × Y → ℝ≥0∞) :
    uniformAvg (X × Y) g = uniformAvg X fun x => uniformAvg Y fun y => g (x, y) := by
  simp only [uniformAvg, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

/-- Two uniform averages commute. -/
theorem uniformAvg_comm (X Y : Type) [Fintype X] [Fintype Y] (g : X → Y → ℝ≥0∞) :
    (uniformAvg X fun x => uniformAvg Y fun y => g x y) =
      uniformAvg Y fun y => uniformAvg X fun x => g x y := by
  simp only [uniformAvg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The uniform average is invariant under an equivalence. -/
theorem uniformAvg_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (g : Y → ℝ≥0∞) :
    uniformAvg Y g = uniformAvg X (g ∘ e) := by
  simp only [uniformAvg, Fintype.card_congr e]
  exact (e.sum_comp fun y => (Fintype.card Y : ℝ≥0∞)⁻¹ * g y).symm

/-- The uniform average over the functions on `Fin (k + 1)`: the first value, then the tail. -/
theorem uniformAvg_fin_succ (X : Type) [Fintype X] (k : ℕ) (g : (Fin (k + 1) → X) → ℝ≥0∞) :
    uniformAvg (Fin (k + 1) → X) g =
      uniformAvg X fun x => uniformAvg (Fin k → X) fun v => g (Fin.cons x v) := by
  rw [uniformAvg_equiv (Fin.consEquiv fun _ => X), uniformAvg_prod]
  rfl

end CatCrypt.ForMathlib

end
