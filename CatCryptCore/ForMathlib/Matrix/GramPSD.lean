/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-!
# Positive semidefiniteness through a Gram matrix

For a complex matrix `J` with columns indexed by `l` and real coefficients `D`, the matrix
`J D Jᴴ` is positive semidefinite iff `(JᴴJ) D (JᴴJ)` is. The second matrix has size `l × l`,
so positivity of a sum of real multiples of rank-one terms is decided on the Gram matrix of the
vectors rather than on the ambient matrix.

## Main results

* `Matrix.mul_diagonal_mul_conjTranspose` — `K D Kᴴ` is the sum of the rank-one terms of the
  columns of `K`, weighted by `D`.
* `Matrix.range_conjTranspose_mul_self` — the range of `JᴴJ` is the range of `Jᴴ`.
* `Matrix.posSemidef_iff_gram` — `J D Jᴴ ⪰ 0 ↔ (JᴴJ) D (JᴴJ) ⪰ 0`.
* `List.sum_map_ite_eq_filter` — summing a conditional along a list is summing along the
  filtered list.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace Matrix

/-- `K D Kᴴ` for a diagonal `D` is the sum of the rank-one terms of the columns of `K`. -/
theorem mul_diagonal_mul_conjTranspose {m l : Type*} [Fintype l] [DecidableEq l]
    (K : Matrix m l ℂ) (d : l → ℂ) :
    K * Matrix.diagonal d * Kᴴ =
      ∑ x, d x • Matrix.vecMulVec (fun r => K r x) (star fun r => K r x) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Pi.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

section Gram

variable {m l : Type*} [Fintype m] [Fintype l]

/-- The range of `JᴴJ` is the range of `Jᴴ`. -/
theorem range_conjTranspose_mul_self (J : Matrix m l ℂ) :
    LinearMap.range (Jᴴ * J).mulVecLin = LinearMap.range Jᴴ.mulVecLin := by
  classical
  have hle : LinearMap.range (Jᴴ * J).mulVecLin ≤ LinearMap.range Jᴴ.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 : (Jᴴ * J).rank = J.rank := Matrix.rank_conjTranspose_mul_self J
  have h2 : Jᴴ.rank = J.rank := Matrix.rank_conjTranspose J
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, h1, h2]

/-- **Structural reduction.** For columns `J` and real coefficients `D`, `J D Jᴴ` is positive
    semidefinite iff `T = (JᴴJ) D (JᴴJ)` is. -/
theorem posSemidef_iff_gram [DecidableEq l] (J : Matrix m l ℂ) (D : l → ℝ) :
    (J * Matrix.diagonal (fun k => (D k : ℂ)) * Jᴴ).PosSemidef ↔
      (Jᴴ * J * Matrix.diagonal (fun k => (D k : ℂ)) * (Jᴴ * J)).PosSemidef := by
  set Dc : Matrix l l ℂ := Matrix.diagonal fun k => (D k : ℂ) with hDc
  have hDh : Dcᴴ = Dc := by
    rw [hDc, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp
  constructor
  · intro hA
    have e : Jᴴ * J * Dc * (Jᴴ * J) = Jᴴ * (J * Dc * Jᴴ) * J := by
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hA.conjTranspose_mul_mul_same J
  · intro hT
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hT ⊢
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
    · have hy : Jᴴ *ᵥ x ∈ LinearMap.range (Jᴴ * J).mulVecLin := by
        rw [range_conjTranspose_mul_self]
        exact ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := hy
      rw [Matrix.mulVecLin_apply] at hw
      have e1 : star x ⬝ᵥ (J * Dc * Jᴴ) *ᵥ x = star (Jᴴ *ᵥ x) ⬝ᵥ Dc *ᵥ (Jᴴ *ᵥ x) := by
        simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      have e2 : star ((Jᴴ * J) *ᵥ w) ⬝ᵥ Dc *ᵥ ((Jᴴ * J) *ᵥ w) =
          star w ⬝ᵥ (Jᴴ * J * Dc * (Jᴴ * J)) *ᵥ w := by
        simp only [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      rw [e1, ← hw, e2]
      exact hT.2 w

end Gram

end Matrix

namespace List

/-- Summing a conditional along a list is summing along the filtered list. -/
theorem sum_map_ite_eq_filter {α β : Type*} [AddCommMonoid β] (p : α → Bool) (f : α → β)
    (xs : List α) :
    (xs.map fun x => if p x then f x else 0).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true <;> simp [hx, ih]

end List
