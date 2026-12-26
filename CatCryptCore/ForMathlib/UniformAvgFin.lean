/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.UniformAvg

/-!
# Uniform averages of functions on `Fin` and on function spaces

Uniform averages over function types: a weighted sum commutes with an average, a uniform value
written into one coordinate of a uniform function leaves it uniform, the average over functions
on `Fin (k + 1)` splits off the last value, and a function of the first `e` values of a
uniform function on `Fin L` averages as over `Fin e`.

## Main results

* `sum_mul_uniformAvg`: a weighted finite sum commutes with a uniform average.
* `uniformAvg_update`: invariance of the uniform average under `Function.update` at a
  uniform value.
* `uniformAvg_fin_snoc`: the average over `Fin (k + 1) → X` as the first `k` values, then
  the last.
* `uniformAvg_castLE`: the average of a function of a prefix of a uniform function.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.ForMathlib

/-- A weighted finite sum commutes with a uniform average. -/
theorem sum_mul_uniformAvg {Z : Type} [Fintype Z] (X : Type) [Fintype X]
    (μ : Z → ℝ≥0∞) (g : Z → X → ℝ≥0∞) :
    (∑ z, μ z * uniformAvg X fun x => g z x) = uniformAvg X fun x => ∑ z, μ z * g z x := by
  simp only [uniformAvg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- A value drawn uniformly and written into one coordinate of a uniform function leaves the
function uniform. -/
theorem uniformAvg_update {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    [Nonempty X] (i : ι) (g : (ι → X) → ℝ≥0∞) :
    (uniformAvg X fun x => uniformAvg (ι → X) fun σ => g (Function.update σ i x)) =
      uniformAvg (ι → X) g := by
  have hinv : Function.Involutive fun p : X × (ι → X) => (p.2 i, Function.update p.2 i p.1) := by
    intro p
    simp
  calc _ = uniformAvg (X × (ι → X)) fun p => g (Function.update p.2 i p.1) :=
        (uniformAvg_prod _ _ _).symm
    _ = uniformAvg (X × (ι → X)) fun p => g p.2 := by
        rw [uniformAvg_equiv hinv.toPerm]
        simp [Function.comp_def]
    _ = _ := by
        rw [uniformAvg_prod]
        simp [uniformAvg_const]

/-- The uniform average over the functions on `Fin (k + 1)`: the first `k` values, then the
last. -/
theorem uniformAvg_fin_snoc (X : Type) [Fintype X] (k : ℕ)
    (g : (Fin (k + 1) → X) → ℝ≥0∞) :
    uniformAvg (Fin (k + 1) → X) g =
      uniformAvg (Fin k → X) fun v => uniformAvg X fun x => g (Fin.snoc v x) := by
  rw [uniformAvg_equiv (Fin.snocEquiv fun _ => X), uniformAvg_prod, uniformAvg_comm]
  rfl

/-- The uniform average of a function of the first `e` values of a uniform function on
`Fin L`. -/
theorem uniformAvg_castLE (X : Type) [Fintype X] [Nonempty X] {e L : ℕ} (h : e ≤ L)
    (g : (Fin e → X) → ℝ≥0∞) :
    (uniformAvg (Fin L → X) fun σ => g fun i => σ (Fin.castLE h i)) =
      uniformAvg (Fin e → X) g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  revert h
  induction d with
  | zero =>
    intro h
    rfl
  | succ d ih =>
    intro h
    have hs : ∀ (v : Fin (e + d) → X) (x : X),
        (fun i : Fin e => (Fin.snoc v x : Fin (e + d + 1) → X) (Fin.castLE h i)) =
          fun i => v (Fin.castLE (Nat.le_add_right e d) i) := by
      intro v x
      funext i
      simp only [Fin.snoc, Fin.val_castLE]
      rw [dite_eq_left (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right e d))]
      rfl
    change uniformAvg (Fin (e + d + 1) → X) (fun σ => g fun i => σ (Fin.castLE h i)) = _
    rw [uniformAvg_fin_snoc X (e + d)]
    simp only [hs, uniformAvg_const]
    exact ih _

end CatCrypt.ForMathlib

end
