/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.PRFChain

/-!
# Splitting the square roots of `chainBound`

`chainBound q₁ q₂ Λ ε ζ x₁ x₀` holds the one-wayness terms `x₁`, `x₀` under the square roots
`4 √(q₁ (4 q₁ (x_b + Λ)))`. When `x_b = a_b + y` with `a_b` an advantage of a reduction and `y`
a numeric term, `√(u + v) ≤ √u + √v` separates the square-root terms of the advantages from
`chainBound` at `y`, `y`, a closed numeric term. `chainBound_lt_one` bounds that term below `1`
at the query counts and parameter sizes of ML-KEM-512 with `2 ^ 30` queries per round.

## Main results

* `sqrtTerm_add_le` — `4 √(q (4 q (x + y))) ≤ 4 √(q (4 q x)) + 4 √(q (4 q y))`
* `chainBound_add_le` — `chainBound` at one-wayness terms `x₁ + y`, `x₀ + y` is at most the
  square-root terms of `x₁`, `x₀` plus `chainBound` at `y`, `y`
* `rpow_half_le_of_le_sq` — `x ^ (1 / 2) ≤ z` when `x ≤ z ^ 2`
* `chainBound_lt_one` — `chainBound` at at most `2 ^ 31` and `2 ^ 32` queries and small terms
  is below `1`
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Quantum.QROM.PRFChain

/-- `4 √(q (4 q (x + y))) ≤ 4 √(q (4 q x)) + 4 √(q (4 q y))`. -/
theorem sqrtTerm_add_le (q x y : ℝ≥0∞) :
    4 * (q * (4 * q * (x + y))) ^ (1 / 2 : ℝ) ≤
      4 * (q * (4 * q * x)) ^ (1 / 2 : ℝ) + 4 * (q * (4 * q * y)) ^ (1 / 2 : ℝ) := by
  rw [show q * (4 * q * (x + y)) = q * (4 * q * x) + q * (4 * q * y) by ring,
    ← mul_add (4 : ℝ≥0∞)]
  exact mul_le_mul_right (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)) 4

/-- `chainBound` at the one-wayness terms `x₁ + y` and `x₀ + y` is at most the square-root
terms `4 √(q₁ (4 q₁ x₁))`, `4 √(q₁ (4 q₁ x₀))` plus `chainBound` at `y` and `y`. -/
theorem chainBound_add_le (q₁ q₂ : ℕ) (Λ ε ζ x₁ x₀ y : ℝ≥0∞) :
    chainBound q₁ q₂ Λ ε ζ (x₁ + y) (x₀ + y) ≤
      4 * ((q₁ : ℝ≥0∞) * (4 * (q₁ : ℝ≥0∞) * x₁)) ^ (1 / 2 : ℝ) +
        4 * ((q₁ : ℝ≥0∞) * (4 * (q₁ : ℝ≥0∞) * x₀)) ^ (1 / 2 : ℝ) +
        chainBound q₁ q₂ Λ ε ζ y y := by
  have h₁ := sqrtTerm_add_le q₁ x₁ (y + Λ)
  have h₀ := sqrtTerm_add_le q₁ x₀ (y + Λ)
  unfold chainBound
  rw [add_assoc x₁, add_assoc x₀]
  refine (add_le_add (add_le_add (add_le_add h₁ le_rfl) h₀) le_rfl).trans (le_of_eq ?_)
  ring

/-- `x ^ (1 / 2) ≤ z` when `x ≤ z ^ 2`. -/
theorem rpow_half_le_of_le_sq {x z : ℝ≥0∞} (h : x ≤ z ^ 2) : x ^ (1 / 2 : ℝ) ≤ z := by
  calc x ^ (1 / 2 : ℝ) ≤ (z ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = z := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `chainBound` at at most `2 ^ 31` and `2 ^ 32` queries is below `1` when the failure,
collision and seed terms are at most `2⁻⁷⁶` and the one-wayness term plus the failure term is
at most `2⁻⁷⁴`. -/
theorem chainBound_lt_one {q₁ q₂ : ℕ} {Λ ε ζ y : ℝ≥0∞} (hq₁ : (q₁ : ℝ≥0∞) ≤ 2 ^ 31)
    (hq₂ : (q₂ : ℝ≥0∞) ≤ 2 ^ 32) (hΛ : Λ ≤ (2 ^ 76)⁻¹) (hε : ε ≤ (2 ^ 76)⁻¹)
    (hζ : ζ ≤ (2 ^ 76)⁻¹) (hy : y + Λ ≤ (2 ^ 74)⁻¹) :
    chainBound q₁ q₂ Λ ε ζ y y < 1 := by
  have hS : ((q₁ : ℝ≥0∞) * (4 * (q₁ : ℝ≥0∞) * (y + Λ))) ^ (1 / 2 : ℝ) ≤ (2 ^ 5)⁻¹ := by
    refine rpow_half_le_of_le_sq ?_
    calc (q₁ : ℝ≥0∞) * (4 * (q₁ : ℝ≥0∞) * (y + Λ))
        ≤ 2 ^ 31 * (4 * 2 ^ 31 * (2 ^ 74)⁻¹) := by
          gcongr
      _ ≤ ((2 ^ 5)⁻¹) ^ 2 := by
          rw [← ENNReal.inv_pow, ← pow_mul, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_add,
            ← mul_assoc, ← pow_add, show (2 : ℝ≥0∞) ^ 74 = 2 ^ (31 + (2 + 31)) * 2 ^ 10 by
              rw [← pow_add], ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hΛ' : Λ ^ (1 / 2 : ℝ) ≤ (2 ^ 38)⁻¹ :=
    rpow_half_le_of_le_sq (hΛ.trans (le_of_eq (by rw [← ENNReal.inv_pow, ← pow_mul])))
  have hζ' : ζ ^ (1 / 2 : ℝ) ≤ (2 ^ 38)⁻¹ :=
    rpow_half_le_of_le_sq (hζ.trans (le_of_eq (by rw [← ENNReal.inv_pow, ← pow_mul])))
  have hΛ0 : Λ ≤ (2 ^ 74)⁻¹ := le_add_self.trans hy
  unfold chainBound
  calc _ ≤ (4 : ℝ≥0∞) * (2 ^ 5)⁻¹ + (8 * 2 ^ 31 * (2 ^ 38)⁻¹ + ((2 ^ 74)⁻¹ + (2 ^ 76)⁻¹) +
          8 * 2 ^ 31 * (2 ^ 38)⁻¹) + 4 * (2 ^ 5)⁻¹ +
        2 * (8 * 2 ^ 31 * (2 ^ 38)⁻¹ +
          (8 * 2 ^ 32 * (2 ^ 38)⁻¹ + (2 ^ 74)⁻¹ + 8 * 2 ^ 31 * (2 ^ 38)⁻¹)) := by
        gcongr
    _ < 1 := by
        rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top]
        simp only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ne_eq,
          ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.inv_eq_top, ENNReal.pow_eq_top_iff,
          ENNReal.ofNat_ne_top, pow_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, and_false,
          or_self, not_false_eq_true]
        norm_num

end CatCrypt.Quantum.QROM.PRFChain

end

end
