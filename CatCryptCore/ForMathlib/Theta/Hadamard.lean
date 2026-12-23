/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring

/-!
# The Hadamard transform on `(ℤ/2)^g` and the theta squaring identity

The level-two theta coordinates of a `g`-dimensional principally polarised abelian variety are
indexed by `(ℤ/2)^g`. The Hadamard transform `H` on functions `(ℤ/2)^g → R` has matrix
`H a b = (-1)^(a · b)`. It satisfies `H ∘ H = 2^g · id`, and it turns the pointwise product into
the convolution over `(ℤ/2)^g`:
`H (H x · H y) = 2^g · (x ⋆ y)` with `(x ⋆ y) c = ∑ a, x a * y (a + c)`. For `x = y` this is the
squaring identity behind the theta duplication formula of the dimension-1, 2 and 4 isogeny
chains.

## Main definitions

* `Theta.sgn` — the sign `(-1)^t` of an element of `ℤ/2`;
* `Theta.chi` — the character `(-1)^(a · b)` of `(ℤ/2)^g`;
* `Theta.hadamard` — the Hadamard matrix over a commutative ring.

## Main results

* `Theta.hadamard_hadamard` — `H * H = 2^g • 1`;
* `Theta.hadamard_mulVec_mul_mulVec` — the convolution identity;
* `Theta.hadamard_mulVec_sq` — the squaring identity;
* `Theta.hadamard_sq_one`, `Theta.hadamard_sq_two` — the squaring identity for `g = 1` and
  `g = 2` in coordinates.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Theta

/-- The sign `(-1)^t` of an element of `ℤ/2`. -/
def sgn (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

/-- The character `(-1)^(a · b)` of `(ℤ/2)^g`, as a product of coordinate signs. -/
def chi {g : ℕ} (a b : Fin g → ZMod 2) : ℤ := ∏ i, sgn (a i * b i)

/-- The Hadamard matrix on `(ℤ/2)^g` over a commutative ring. -/
def hadamard (R : Type*) [CommRing R] (g : ℕ) : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) R :=
  Matrix.of fun a b => (chi a b : R)

/-- Coordinate identity: the signs of a pair sum to `2` when the pair agrees and to `0`
otherwise. -/
lemma sum_sgn_mul (s t : ZMod 2) :
    ∑ x : ZMod 2, sgn (s * x) * sgn (x * t) = if s = t then 2 else 0 := by
  revert s t; decide

/-- The sign is additive in the second factor. -/
lemma sgn_mul_add (s t u : ZMod 2) : sgn (s * (t + u)) = sgn (s * t) * sgn (s * u) := by
  revert s t u; decide

/-- The sum of the signs over one coordinate vanishes off zero. -/
lemma sum_sgn_right (e : ZMod 2) : ∑ x : ZMod 2, sgn (x * e) = if e = 0 then 2 else 0 := by
  revert e; decide

/-- Over `ℤ/2`, `c + a + d = 0` iff `d = a + c`. -/
lemma zmod_two_add_eq (s t u : ZMod 2) : s + t + u = 0 ↔ u = t + s := by
  revert s t u; decide

/-- The sum of the character over its first argument vanishes off zero. -/
lemma sum_chi_right {g : ℕ} (e : Fin g → ZMod 2) :
    ∑ b : Fin g → ZMod 2, chi b e = if e = 0 then 2 ^ g else 0 := by
  have h : ∑ b : Fin g → ZMod 2, chi b e = ∏ i, ∑ x : ZMod 2, sgn (x * e i) := by
    rw [Finset.prod_univ_sum]
    simp [chi]
  rw [h]
  simp_rw [sum_sgn_right]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

/-- The character is additive in its second argument. -/
lemma chi_add {g : ℕ} (a b c : Fin g → ZMod 2) : chi a (b + c) = chi a b * chi a c := by
  simp [chi, sgn_mul_add, Finset.prod_mul_distrib]

/-- The character is symmetric. -/
lemma chi_comm {g : ℕ} (a b : Fin g → ZMod 2) : chi a b = chi b a := by
  grind [chi, mul_comm]

/-- The orthogonality relation of the character. -/
lemma sum_chi_mul {g : ℕ} (a c : Fin g → ZMod 2) :
    ∑ b : Fin g → ZMod 2, chi a b * chi b c = if a = c then 2 ^ g else 0 := by
  have h : ∑ b : Fin g → ZMod 2, chi a b * chi b c =
      ∏ i, ∑ x : ZMod 2, sgn (a i * x) * sgn (x * c i) := by
    rw [Finset.prod_univ_sum]
    simp [chi, Finset.prod_mul_distrib]
  rw [h]
  simp_rw [sum_sgn_mul]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

/-- The Hadamard matrix squares to `2^g` times the identity. -/
theorem hadamard_hadamard (R : Type*) [CommRing R] (g : ℕ) :
    hadamard R g * hadamard R g = (2 : R) ^ g • (1 : Matrix _ _ R) := by
  ext a c
  have h := congrArg (fun z : ℤ => (z : R)) (sum_chi_mul a c)
  simp only [Int.cast_sum, Int.cast_mul] at h
  simp only [hadamard, Matrix.mul_apply, Matrix.of_apply, h, Matrix.smul_apply, Matrix.one_apply]
  by_cases hac : a = c <;> simp [hac]

/-- A triple sum of characters is concentrated on one point. -/
lemma sum_chi_three {g : ℕ} (a d c : Fin g → ZMod 2) :
    ∑ b : Fin g → ZMod 2, chi c b * (chi b a * chi b d) = if d = a + c then 2 ^ g else 0 := by
  have h : ∀ b, chi c b * (chi b a * chi b d) = chi b (c + a + d) := by
    intro b
    rw [chi_add, chi_add, chi_comm c b]
    ring
  simp_rw [h, sum_chi_right]
  have h2 : c + a + d = 0 ↔ d = a + c := by
    simp [funext_iff, zmod_two_add_eq]
  simp [h2]

/-- The Hadamard transform turns the pointwise product into the convolution. -/
theorem hadamard_mulVec_mul_mulVec (R : Type*) [CommRing R] {g : ℕ} (x y : (Fin g → ZMod 2) → R) :
    hadamard R g *ᵥ ((hadamard R g *ᵥ x) * (hadamard R g *ᵥ y)) =
      (2 : R) ^ g • fun c => ∑ a, x a * y (a + c) := by
  ext c
  have hk : ∀ a d, ∑ b, (chi c b : R) * ((chi b a : R) * (chi b d : R)) =
      if d = a + c then (2 : R) ^ g else 0 := by
    intro a d
    have h := congrArg (fun z : ℤ => (z : R)) (sum_chi_three a d c)
    simp only [Int.cast_sum, Int.cast_mul] at h
    rw [h]
    split_ifs <;> simp
  calc _ = ∑ b, ∑ a, ∑ d, (chi c b : R) * ((chi b a : R) * (chi b d : R)) * (x a * y d) := by
        simp only [hadamard, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
    _ = ∑ a, ∑ d, (∑ b, (chi c b : R) * ((chi b a : R) * (chi b d : R))) * (x a * y d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = _ := by
        simp [hk, Finset.mul_sum]

/-- The squaring identity: `H (H x)² = 2^g · (x ⋆ x)`. -/
theorem hadamard_mulVec_sq (R : Type*) [CommRing R] {g : ℕ} (x : (Fin g → ZMod 2) → R) :
    hadamard R g *ᵥ ((hadamard R g *ᵥ x) * (hadamard R g *ᵥ x)) =
      (2 : R) ^ g • fun c => ∑ a, x a * x (a + c) :=
  hadamard_mulVec_mul_mulVec R x x

/-- Squaring identity for `g = 1` in coordinates. -/
theorem hadamard_sq_one (R : Type*) [CommRing R] (x : (Fin 1 → ZMod 2) → R) :
    let y := (hadamard R 1 *ᵥ x) * (hadamard R 1 *ᵥ x)
    (hadamard R 1 *ᵥ y) (fun _ => 0) = 2 * (x (fun _ => 0) ^ 2 + x (fun _ => 1) ^ 2) ∧
    (hadamard R 1 *ᵥ y) (fun _ => 1) = 4 * (x (fun _ => 0) * x (fun _ => 1)) := by
  intro y
  have h := congrFun (hadamard_mulVec_sq R x)
  have hu : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by decide
  have hn : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ (fun _ => 1) := by decide
  have e00 : ((fun _ : Fin 1 => (0 : ZMod 2)) + fun _ => 0) = fun _ => 0 := by decide
  have e10 : ((fun _ : Fin 1 => (1 : ZMod 2)) + fun _ => 0) = fun _ => 1 := by decide
  have e01 : ((fun _ : Fin 1 => (0 : ZMod 2)) + fun _ => 1) = fun _ => 1 := by decide
  have e11 : ((fun _ : Fin 1 => (1 : ZMod 2)) + fun _ => 1) = fun _ => 0 := by decide
  have h0 := h (fun _ => 0)
  have h1 := h (fun _ => 1)
  simp only [Pi.smul_apply, smul_eq_mul, pow_one, hu, Finset.sum_pair hn, e00, e10, e01,
    e11] at h0 h1
  constructor
  · rw [h0]; ring
  · rw [h1]; ring

/-- Squaring identity for `g = 2` in coordinates, with coordinates `x_{ij}`. -/
theorem hadamard_sq_two (R : Type*) [CommRing R] (x : (Fin 2 → ZMod 2) → R) :
    let y := (hadamard R 2 *ᵥ x) * (hadamard R 2 *ᵥ x)
    (hadamard R 2 *ᵥ y) (![0, 0] : Fin 2 → ZMod 2) =
      4 * (x (![0, 0] : Fin 2 → ZMod 2) ^ 2 + x (![0, 1] : Fin 2 → ZMod 2) ^ 2 +
        x (![1, 0] : Fin 2 → ZMod 2) ^ 2 + x (![1, 1] : Fin 2 → ZMod 2) ^ 2) := by
  intro y
  have hu : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    decide
  have h0 := congrFun (hadamard_mulVec_sq R x) (![0, 0] : Fin 2 → ZMod 2)
  have hz : (![0, 0] : Fin 2 → ZMod 2) = 0 := by decide
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h0
  change (hadamard R 2 *ᵥ ((hadamard R 2 *ᵥ x) * (hadamard R 2 *ᵥ x))) _ = _
  rw [h0]
  simp only [hz, add_zero]
  ring

end Theta
