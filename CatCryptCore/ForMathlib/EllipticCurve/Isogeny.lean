/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Coordinate isogenies of Weierstrass curves

An isogeny of Weierstrass curves over a field `F` is stated in coordinates: a homomorphism of
the groups of points `W₁.Point →+ W₂.Point` whose action on x-coordinates is a rational function
`xNum / xDen` in lowest terms with `natDegree xDen < natDegree xNum` (the origin is sent to the
origin), and whose kernel consists of the origin and the points at which `xDen` vanishes.
Mathlib has the groups of points (`WeierstrassCurve.Affine.Point`) and their base change, but no
notion of isogeny.

Composition of the x-maps is the homogenised composition `homogComp`:
`c ∘ (a / b) = homogComp c m a b / homogComp d m a b` for `c / d` of degree `m`.

The coordinate isogenies are the morphisms of the preadditive category of
`CatCryptCore.ForMathlib.CategoryTheory.Isogeny` at elliptic Weierstrass curves: the Hom group
from `W₁` to `W₂` is the subgroup of `W₁.Point →+ W₂.Point` of maps that are zero or the map of an
`Isogeny`, composition is `Isogeny.comp`, `IsogenyCat.DualStructure.dual` is the dual isogeny and
`IsogenyCat.DegreeStructure.deg` is `Isogeny.degree`. That instance needs the multiplication
maps, the dual isogeny and the closure of the Hom sets under addition, which are not stated here.

## Main definitions

* `homogComp c m a b`: the polynomial `∑_{i ≤ m} c_i a^i b^(m - i)`.
* `xCoord`: the x-coordinate of a point, `0` at the origin.
* `Isogeny W₁ W₂`: a coordinate isogeny.
* `Isogeny.degree`, `Isogeny.IsSeparable`, `Isogeny.kernel`.
* `Isogeny.comp`: the composite isogeny.

## Main results

* `isCoprime_homogComp`: the homogenised composition of fractions in lowest terms is in lowest
  terms.
* `Isogeny.degree_comp`, `Isogeny.exists_comp`: isogenies compose and degrees multiply.
* `mul_wronskian_homogComp`: the chain rule for the Wronskian of a homogenised composition.
* `Isogeny.isSeparable_comp`: the composite of separable isogenies is separable.
* `Isogeny.mem_kernel_iff`, `Isogeny.mem_kernel_iff_mem_roots`: the kernel is the origin and the
  poles of the x-map.
* `Isogeny.card_kernel`: a separable isogeny of elliptic curves over an algebraically closed
  field has `degree` kernel points.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, II.2, III.4.
* L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, §12.2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.EllipticCurve

open Polynomial

/-! ## Homogenised composition -/

section HomogComp

variable {F : Type*} [Field F]

/-- The homogenised composition `∑_{i ≤ m} c_i a^i b^(m - i)`. For `natDegree c ≤ m` and
`b(z) ≠ 0` its value at `z` is `b(z)^m c(a(z) / b(z))`. -/
def homogComp (c : F[X]) (m : ℕ) (a b : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (m + 1), C (c.coeff i) * a ^ i * b ^ (m - i)

/-- The value of `homogComp` as a sum. -/
theorem aeval_homogComp {K : Type*} [Field K] [Algebra F K] (c : F[X]) (m : ℕ) (a b : F[X])
    (z : K) :
    aeval z (homogComp c m a b) = ∑ i ∈ Finset.range (m + 1),
      algebraMap F K (c.coeff i) * aeval z a ^ i * aeval z b ^ (m - i) := by
  simp [homogComp]

/-- The value of `homogComp` at a point where `b` does not vanish. -/
theorem aeval_homogComp_of_ne_zero {K : Type*} [Field K] [Algebra F K] {c : F[X]} {m : ℕ}
    (a b : F[X]) (hc : c.natDegree ≤ m) {z : K} (hb : aeval z b ≠ 0) :
    aeval z (homogComp c m a b) = aeval z b ^ m * aeval (aeval z a / aeval z b) c := by
  rw [aeval_homogComp, aeval_eq_sum_range' (Nat.lt_succ_of_le hc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow, pow_sub₀ _ hb hi']
  field_simp

/-- The value of `homogComp` at a zero of `b`: only the term `i = m` remains. -/
theorem aeval_homogComp_of_eq_zero {K : Type*} [Field K] [Algebra F K] (c : F[X]) (m : ℕ)
    (a b : F[X]) {z : K} (hb : aeval z b = 0) :
    aeval z (homogComp c m a b) = algebraMap F K (c.coeff m) * aeval z a ^ m := by
  rw [aeval_homogComp, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self,
    pow_zero, mul_one]
  intro i hi
  have hmi : m - i ≠ 0 := by
    have := Finset.mem_range.mp hi
    omega
  simp [hb, zero_pow hmi]

/-- The value of `homogComp` at a point of `F` where `b` does not vanish. -/
theorem eval_homogComp_of_ne_zero {c : F[X]} {m : ℕ} (a b : F[X]) (hc : c.natDegree ≤ m) {x : F}
    (hb : b.eval x ≠ 0) :
    (homogComp c m a b).eval x = b.eval x ^ m * c.eval (a.eval x / b.eval x) := by
  simpa [coe_aeval_eq_eval] using aeval_homogComp_of_ne_zero (K := F) a b hc (z := x) (by simpa)

/-- The value of `homogComp` at a zero of `b` in `F`. -/
theorem eval_homogComp_of_eq_zero (c : F[X]) (m : ℕ) (a b : F[X]) {x : F} (hb : b.eval x = 0) :
    (homogComp c m a b).eval x = c.coeff m * a.eval x ^ m := by
  simpa [coe_aeval_eq_eval] using aeval_homogComp_of_eq_zero (K := F) c m a b (z := x) (by simpa)

/-- The terms `i < m` of `homogComp` have degree less than `deg a * m` when `deg b < deg a`. -/
private theorem natDegree_sum_range_lt (k : ℕ → F) {a b : F[X]} {m : ℕ} (hm : 0 < m)
    (hab : b.natDegree < a.natDegree) :
    (∑ i ∈ Finset.range m, C (k i) * a ^ i * b ^ (m - i)).natDegree < a.natDegree * m := by
  have hterm : ∀ i ∈ Finset.range m,
      (C (k i) * a ^ i * b ^ (m - i)).natDegree ≤ a.natDegree * m - 1 := by
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    have hdeg : (C (k i) * a ^ i * b ^ (m - i)).natDegree ≤
        i * a.natDegree + (m - i) * b.natDegree := by
      calc _ ≤ (C (k i) * a ^ i).natDegree + (b ^ (m - i)).natDegree := natDegree_mul_le
        _ ≤ i * a.natDegree + (m - i) * b.natDegree := by
          gcongr
          · exact (natDegree_C_mul_le _ _).trans natDegree_pow_le
          · exact natDegree_pow_le
    have hj : (m - i) * b.natDegree < (m - i) * a.natDegree :=
      Nat.mul_lt_mul_of_pos_left hab (by omega)
    have hm' : a.natDegree * m = i * a.natDegree + (m - i) * a.natDegree := by
      rw [← add_mul, Nat.add_sub_cancel' hi'.le, mul_comm]
    grind
  have hpos : 0 < a.natDegree * m := Nat.mul_pos (by omega) hm
  have := natDegree_sum_le_of_forall_le _ _ hterm
  grind

/-- The degree of `homogComp` when `c` has degree `m` and `deg b < deg a`. -/
theorem natDegree_homogComp {c a b : F[X]} {m : ℕ} (hc : c.natDegree = m) (hm : 0 < m)
    (hab : b.natDegree < a.natDegree) :
    (homogComp c m a b).natDegree = a.natDegree * m := by
  have hcm : c.coeff m ≠ 0 := by
    grind [leadingCoeff_eq_zero, coeff_natDegree, natDegree_zero]
  have hlast : (C (c.coeff m) * a ^ m * b ^ (m - m)).natDegree = a.natDegree * m := by
    rw [Nat.sub_self, pow_zero, mul_one, natDegree_C_mul hcm, natDegree_pow, mul_comm]
  rw [homogComp, Finset.sum_range_succ, natDegree_add_eq_right_of_natDegree_lt, hlast]
  rw [hlast]
  exact natDegree_sum_range_lt _ hm hab

/-- The degree of `homogComp` when `d` has degree less than `m` and `deg b < deg a`. -/
theorem natDegree_homogComp_lt {d a b : F[X]} {m : ℕ} (hd : d.natDegree < m)
    (hab : b.natDegree < a.natDegree) :
    (homogComp d m a b).natDegree < a.natDegree * m := by
  rw [homogComp, Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt hd, map_zero, zero_mul,
    zero_mul, add_zero]
  exact natDegree_sum_range_lt _ (by omega) hab

/-- The homogenised composition of two fractions in lowest terms is in lowest terms, when the
outer numerator has degree `m` and the outer denominator less. -/
theorem isCoprime_homogComp {c d a b : F[X]} {m : ℕ} (hcd : IsCoprime c d) (hab : IsCoprime a b)
    (hc : c.natDegree = m) (hd : d.natDegree < m) :
    IsCoprime (homogComp c m a b) (homogComp d m a b) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F)]
  intro z
  by_cases hb : aeval z b = 0
  · left
    have ha : aeval z a ≠ 0 := by
      grind [aeval_ne_zero_of_isCoprime]
    have hcm : c.coeff m ≠ 0 := by
      grind [leadingCoeff_eq_zero, coeff_natDegree, natDegree_zero]
    rw [aeval_homogComp_of_eq_zero c m a b hb]
    simp [hcm, ha]
  · rcases aeval_ne_zero_of_isCoprime hcd (aeval z a / aeval z b) with h | h
    · left
      rw [aeval_homogComp_of_ne_zero a b hc.le hb]
      exact mul_ne_zero (pow_ne_zero _ hb) h
    · right
      rw [aeval_homogComp_of_ne_zero a b hd.le hb]
      exact mul_ne_zero (pow_ne_zero _ hb) h

/-- Two polynomials over `F` are equal when their values at every point of the algebraic
closure agree. -/
theorem eq_of_forall_aeval_eq {p q : F[X]} (h : ∀ z : AlgebraicClosure F, aeval z p = aeval z q) :
    p = q := by
  apply map_injective (algebraMap F (AlgebraicClosure F)) (algebraMap F _).injective
  apply Polynomial.funext
  intro z
  simpa [eval_map_algebraMap] using h z

/-- `homogComp` is additive in the outer polynomial: the difference. -/
theorem homogComp_sub (c d : F[X]) (m : ℕ) (a b : F[X]) :
    homogComp (c - d) m a b = homogComp c m a b - homogComp d m a b := by
  simp [homogComp, sub_mul, Finset.sum_sub_distrib]

/-- `homogComp` is multiplicative: degrees add. -/
theorem homogComp_mul {c d : F[X]} {p q : ℕ} (a b : F[X]) (hc : c.natDegree ≤ p)
    (hd : d.natDegree ≤ q) :
    homogComp c p a b * homogComp d q a b = homogComp (c * d) (p + q) a b := by
  refine eq_of_forall_aeval_eq fun z => ?_
  rcases em (aeval z b = 0) with hb | hb
  · rw [map_mul, aeval_homogComp_of_eq_zero _ _ _ _ hb, aeval_homogComp_of_eq_zero _ _ _ _ hb,
      aeval_homogComp_of_eq_zero _ _ _ _ hb, coeff_mul_add_eq_of_natDegree_le hc hd]
    simp only [map_mul, pow_add]
    ring
  · rw [map_mul, aeval_homogComp_of_ne_zero a b hc hb, aeval_homogComp_of_ne_zero a b hd hb,
      aeval_homogComp_of_ne_zero a b ((natDegree_mul_le).trans (add_le_add hc hd)) hb]
    simp only [map_mul, pow_add]
    ring

/-- `homogComp` at a larger degree is a power of `b` times `homogComp` at the smaller. -/
theorem homogComp_add_right {c : F[X]} {k : ℕ} (e : ℕ) (a b : F[X]) (hc : c.natDegree ≤ k) :
    homogComp c (k + e) a b = b ^ e * homogComp c k a b := by
  refine eq_of_forall_aeval_eq fun z => ?_
  rcases em (aeval z b = 0) with hb | hb
  · rw [map_mul, aeval_homogComp_of_eq_zero _ _ _ _ hb, aeval_homogComp_of_eq_zero _ _ _ _ hb]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : c.natDegree < k + e), map_pow, hb,
        zero_pow he.ne']
  · rw [map_mul, aeval_homogComp_of_ne_zero a b hc hb,
      aeval_homogComp_of_ne_zero a b (hc.trans (Nat.le_add_right k e)) hb]
    simp only [map_pow]
    ring

/-- The homogenised composition of a nonzero polynomial is nonzero. -/
theorem homogComp_ne_zero {c a b : F[X]} {m : ℕ} (hc0 : c ≠ 0) (hc : c.natDegree ≤ m)
    (hb : b ≠ 0) (hab : b.natDegree < a.natDegree) : homogComp c m a b ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [homogComp_add_right e a b le_rfl]
  refine mul_ne_zero (pow_ne_zero _ hb) ?_
  rcases Nat.eq_zero_or_pos c.natDegree with h0 | hpos
  · rw [h0]
    simp only [homogComp, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.sub_self, ne_eq]
    exact fun h => hc0 (by rw [eq_C_of_natDegree_eq_zero h0, h])
  · intro h
    have := natDegree_homogComp (a := a) (b := b) (rfl : c.natDegree = c.natDegree) hpos hab
    rw [h, natDegree_zero] at this
    have h2 := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hab) hpos
    omega

/-- One term of `homogComp` under the derivative, multiplied by `b`. -/
private theorem mul_derivative_term (k : F) (j e : ℕ) (a b : F[X]) :
    b * derivative (C k * a ^ (j + 1) * b ^ e) = C ((j + 1 + e : ℕ) : F) * derivative b *
      (C k * a ^ (j + 1) * b ^ e) +
      (derivative a * b - a * derivative b) * (C (k * (j + 1 : ℕ)) * a ^ j * b ^ e) := by
  cases e with
  | zero => simp [derivative_mul, derivative_pow_succ]; ring
  | succ e => simp [derivative_mul, derivative_pow_succ]; ring

/-- The constant term of `homogComp` under the derivative, multiplied by `b`. -/
private theorem mul_derivative_term_zero (k : F) (e : ℕ) (b : F[X]) :
    b * derivative (C k * b ^ e) = C (e : F) * derivative b * (C k * b ^ e) := by
  cases e with
  | zero => simp
  | succ e => simp [derivative_mul, derivative_pow_succ]; ring

/-- The chain rule for `homogComp`, multiplied by `b`:
`b (H_{m+1} c)' = (m + 1) b' H_{m+1} c + (a' b - a b') H_m c'`. -/
theorem mul_derivative_homogComp (c : F[X]) (m : ℕ) (a b : F[X]) :
    b * derivative (homogComp c (m + 1) a b) =
      C ((m + 1 : ℕ) : F) * derivative b * homogComp c (m + 1) a b +
      (derivative a * b - a * derivative b) * homogComp (derivative c) m a b := by
  have h1 : ∀ j ∈ Finset.range (m + 1), b * derivative (C (c.coeff (j + 1)) * a ^ (j + 1) *
      b ^ (m + 1 - (j + 1))) = C ((m + 1 : ℕ) : F) * derivative b *
        (C (c.coeff (j + 1)) * a ^ (j + 1) * b ^ (m + 1 - (j + 1))) +
      (derivative a * b - a * derivative b) *
        (C ((derivative c).coeff j) * a ^ j * b ^ (m - j)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have := mul_derivative_term (c.coeff (j + 1)) j (m - j) a b
    rw [show j + 1 + (m - j) = m + 1 by omega] at this
    rw [show m + 1 - (j + 1) = m - j by omega, coeff_derivative, this]
    simp [mul_comm]
  have hL := Finset.sum_range_succ'
    (fun i => b * derivative (C (c.coeff i) * a ^ i * b ^ (m + 1 - i))) (m + 1)
  have hR := Finset.sum_range_succ'
    (fun i => C ((m + 1 : ℕ) : F) * derivative b * (C (c.coeff i) * a ^ i * b ^ (m + 1 - i)))
    (m + 1)
  simp only [homogComp, derivative_sum, Finset.mul_sum] at hL hR ⊢
  rw [hL, hR, Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h0 := mul_derivative_term_zero (c.coeff 0) (m + 1) b
  simp only [pow_zero, mul_one, Nat.sub_zero] at h0 ⊢
  rw [h0]
  ring

/-- The Wronskian of two homogenised compositions, multiplied by `b`: the Wronskian of `a, b`
times the homogenised composition of the Wronskian of `c, d` (the chain rule). -/
theorem mul_wronskian_homogComp {c d : F[X]} {n : ℕ} (a b : F[X]) (hc : c.natDegree ≤ n + 1)
    (hd : d.natDegree ≤ n + 1) :
    b * (derivative (homogComp c (n + 1) a b) * homogComp d (n + 1) a b -
      homogComp c (n + 1) a b * derivative (homogComp d (n + 1) a b)) =
      (derivative a * b - a * derivative b) *
        homogComp (derivative c * d - c * derivative d) (n + (n + 1)) a b := by
  have hc' : (derivative c).natDegree ≤ n := by grind [natDegree_derivative_le]
  have hd' : (derivative d).natDegree ≤ n := by grind [natDegree_derivative_le]
  have e1 := mul_derivative_homogComp c n a b
  have e2 := mul_derivative_homogComp d n a b
  rw [homogComp_sub, ← homogComp_mul a b hc' hd, mul_comm c, ← homogComp_mul a b hd' hc]
  linear_combination homogComp d (n + 1) a b * e1 - homogComp c (n + 1) a b * e2

end HomogComp

/-! ## Isogenies -/

variable {F : Type*} [Field F] [DecidableEq F]

/-- The x-coordinate of a point, with value `0` at the point at infinity. -/
def xCoord {W : WeierstrassCurve.Affine F} : W.Point → F
  | .zero => 0
  | .some x _ _ => x

omit [DecidableEq F] in
/-- Unfolding lemma of `xCoord` at the point at infinity. -/
@[simp] theorem xCoord_zero (W : WeierstrassCurve.Affine F) : xCoord (0 : W.Point) = 0 := rfl

omit [DecidableEq F] in
/-- Negation does not change the x-coordinate. -/
@[simp] theorem xCoord_neg {W : WeierstrassCurve.Affine F} (P : W.Point) :
    xCoord (-P) = xCoord P := by
  cases P with
  | zero => rfl
  | some x y h => simp [WeierstrassCurve.Affine.Point.neg_some, xCoord]

omit [DecidableEq F] in
/-- Two points other than the origin with the same x-coordinate are equal or opposite. -/
theorem eq_or_eq_neg_of_xCoord_eq {W : WeierstrassCurve.Affine F} {P P' : W.Point}
    (hP : P ≠ 0) (hP' : P' ≠ 0) (hx : xCoord P' = xCoord P) : P' = P ∨ P' = -P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    cases P' with
    | zero => exact absurd rfl hP'
    | some x' y' h' =>
      simp only [xCoord] at hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 h.1 hx with hy | hy
      · left; simp [hx, hy]
      · right; simp [WeierstrassCurve.Affine.Point.neg_some, hx, hy]

omit [DecidableEq F] in
/-- Over an algebraically closed field every element is the x-coordinate of a point of an
elliptic curve. -/
theorem exists_xCoord_eq [IsAlgClosed F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (x : F) : ∃ P : W.Point, P ≠ 0 ∧ xCoord P = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (W.a₁ * x + W.a₃) * X + C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)))
    (by rw [degree_quadratic one_ne_zero]; decide)
  have he : W.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hy
    linear_combination hy
  exact ⟨.some x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp he),
    WeierstrassCurve.Affine.Point.some_ne_zero _, rfl⟩

omit [DecidableEq F] in
/-- The x-coordinate of a point of order two is a root of the 2-torsion polynomial. -/
theorem eval_twoTorsionPolynomial_of_eq_neg {W : WeierstrassCurve.Affine F} {P : W.Point}
    (hP : P ≠ 0) (hneg : P = -P) :
    (W.twoTorsionPolynomial.toPoly).eval (xCoord P) = 0 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
    simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and] at hneg
    have he := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    simp only [WeierstrassCurve.Affine.negY] at hneg
    simp only [xCoord, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination (-4) * he + (y + y + W.a₁ * x + W.a₃) * hneg

omit [DecidableEq F] in
/-- The 2-torsion polynomial of an elliptic curve is not zero. -/
theorem twoTorsionPolynomial_toPoly_ne_zero (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    W.twoTorsionPolynomial.toPoly ≠ 0 := by
  rw [Ne, Cubic.toPoly_eq_zero_iff]
  intro h
  have hΔ := W.isUnit_Δ
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.ext_iff] at h
  obtain ⟨h4, hb2, -, hb6⟩ := h
  replace h4 : (4 : F) = 0 := h4
  replace hb2 : W.b₂ = 0 := hb2
  replace hb6 : W.b₆ = 0 := hb6
  have : W.Δ = 0 := by
    rw [WeierstrassCurve.Δ, hb2, hb6]
    linear_combination (-(2 * W.b₄ ^ 3)) * h4
  simp [this] at hΔ

/-- An isogeny of Weierstrass curves over `F` in coordinates: a homomorphism of the groups of
points whose action on x-coordinates is the rational function `xNum / xDen` in lowest terms, with
`natDegree xDen < natDegree xNum` (the pole at infinity: the origin goes to the origin), and
whose kernel is the origin and the points where `xDen` vanishes.
Anchor: Silverman III.4 (Thm III.4.8: a morphism fixing the origin is a homomorphism);
Washington §12.2 (the standard form `(r₁(x), y r₂(x))`). -/
structure Isogeny (W₁ W₂ : WeierstrassCurve.Affine F) where
  /-- The map on points. -/
  toAddMonoidHom : W₁.Point →+ W₂.Point
  /-- The numerator of the x-map. -/
  xNum : F[X]
  /-- The denominator of the x-map. -/
  xDen : F[X]
  /-- The x-map is in lowest terms. -/
  isCoprime : IsCoprime xNum xDen
  /-- The x-map has a pole at infinity. -/
  natDegree_xDen_lt : xDen.natDegree < xNum.natDegree
  /-- A point other than the origin is in the kernel exactly at a pole of the x-map. -/
  map_eq_zero_iff : ∀ P : W₁.Point, P ≠ 0 →
    (toAddMonoidHom P = 0 ↔ xDen.eval (xCoord P) = 0)
  /-- The x-coordinate of the image is the value of the x-map. -/
  map_x : ∀ P : W₁.Point, toAddMonoidHom P ≠ 0 →
    xCoord (toAddMonoidHom P) * xDen.eval (xCoord P) = xNum.eval (xCoord P)

namespace Isogeny

variable {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

/-- The degree: the degree of the x-map as a rational function, which is `natDegree xNum`
(Washington §12.2). -/
def degree (φ : Isogeny W₁ W₂) : ℕ := φ.xNum.natDegree

/-- The degree is positive. -/
theorem degree_pos (φ : Isogeny W₁ W₂) : 0 < φ.degree := by
  grind [degree, natDegree_xDen_lt]

/-- The denominator of the x-map is not zero. -/
theorem xDen_ne_zero (φ : Isogeny W₁ W₂) : φ.xDen ≠ 0 := by
  intro h
  have hu := φ.isCoprime
  rw [h, isCoprime_zero_right] at hu
  have h0 := natDegree_eq_zero_of_isUnit hu
  have hlt := φ.natDegree_xDen_lt
  omega

/-- Separability: the derivative of the x-map is not zero (Washington §12.2). -/
def IsSeparable (φ : Isogeny W₁ W₂) : Prop :=
  derivative φ.xNum * φ.xDen - φ.xNum * derivative φ.xDen ≠ 0

/-- The kernel as a subgroup of the points. -/
def kernel (φ : Isogeny W₁ W₂) : AddSubgroup W₁.Point := φ.toAddMonoidHom.ker

/-- The kernel is the origin and the points at a pole of the x-map. -/
theorem mem_kernel_iff (φ : Isogeny W₁ W₂) (P : W₁.Point) :
    P ∈ φ.kernel ↔ P = 0 ∨ φ.xDen.eval (xCoord P) = 0 := by
  by_cases hP : P = 0
  · simp [hP, kernel]
  · simp [kernel, hP, φ.map_eq_zero_iff P hP]

/-- The kernel is the origin and the points whose x-coordinate is a root of `xDen`. -/
theorem mem_kernel_iff_mem_roots (φ : Isogeny W₁ W₂) (P : W₁.Point) :
    P ∈ φ.kernel ↔ P = 0 ∨ xCoord P ∈ φ.xDen.roots := by
  simp [mem_kernel_iff, mem_roots φ.xDen_ne_zero]

/-- Outside the kernel the denominator of the x-map does not vanish. -/
theorem eval_xDen_ne_zero (φ : Isogeny W₁ W₂) {P : W₁.Point} (hP : φ.toAddMonoidHom P ≠ 0) :
    φ.xDen.eval (xCoord P) ≠ 0 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  exact fun h => hP ((φ.map_eq_zero_iff P hP0).2 h)

/-- Outside the kernel the x-coordinate of the image is the value of the x-map. -/
theorem xCoord_map (φ : Isogeny W₁ W₂) {P : W₁.Point} (hP : φ.toAddMonoidHom P ≠ 0) :
    xCoord (φ.toAddMonoidHom P) = φ.xNum.eval (xCoord P) / φ.xDen.eval (xCoord P) := by
  rw [eq_div_iff (φ.eval_xDen_ne_zero hP)]
  exact φ.map_x P hP

/-- The composite of two isogenies: the map on points is the composite and the x-map is the
homogenised composition of the x-maps. -/
def comp (φ : Isogeny W₁ W₂) (ψ : Isogeny W₂ W₃) : Isogeny W₁ W₃ where
  toAddMonoidHom := ψ.toAddMonoidHom.comp φ.toAddMonoidHom
  xNum := homogComp ψ.xNum ψ.xNum.natDegree φ.xNum φ.xDen
  xDen := homogComp ψ.xDen ψ.xNum.natDegree φ.xNum φ.xDen
  isCoprime := isCoprime_homogComp ψ.isCoprime φ.isCoprime rfl ψ.natDegree_xDen_lt
  natDegree_xDen_lt := by
    rw [natDegree_homogComp rfl ψ.degree_pos φ.natDegree_xDen_lt]
    exact natDegree_homogComp_lt ψ.natDegree_xDen_lt φ.natDegree_xDen_lt
  map_eq_zero_iff := by
    intro P hP
    by_cases hφ : φ.toAddMonoidHom P = 0
    · have hb : φ.xDen.eval (xCoord P) = 0 := (φ.map_eq_zero_iff P hP).1 hφ
      have hD : (homogComp ψ.xDen ψ.xNum.natDegree φ.xNum φ.xDen).eval (xCoord P) = 0 := by
        rw [eval_homogComp_of_eq_zero _ _ _ _ hb,
          coeff_eq_zero_of_natDegree_lt ψ.natDegree_xDen_lt]
        simp
      simp [hφ, hD]
    · have hb := φ.eval_xDen_ne_zero hφ
      rw [AddMonoidHom.comp_apply, ψ.map_eq_zero_iff _ hφ, φ.xCoord_map hφ]
      rw [eval_homogComp_of_ne_zero _ _ ψ.natDegree_xDen_lt.le hb]
      simp [hb]
  map_x := by
    intro P hP
    have hφ : φ.toAddMonoidHom P ≠ 0 := fun h => hP (by simp [h])
    have hb := φ.eval_xDen_ne_zero hφ
    have hψ := ψ.map_x _ hP
    rw [φ.xCoord_map hφ] at hψ
    rw [AddMonoidHom.comp_apply] at hP ⊢
    rw [eval_homogComp_of_ne_zero _ _ ψ.natDegree_xDen_lt.le hb,
      eval_homogComp_of_ne_zero _ _ le_rfl hb, ← hψ]
    ring

/-- The degree of a composite is the product of the degrees (Silverman II.2.4(b)). -/
theorem degree_comp (φ : Isogeny W₁ W₂) (ψ : Isogeny W₂ W₃) :
    (φ.comp ψ).degree = φ.degree * ψ.degree :=
  natDegree_homogComp rfl ψ.degree_pos φ.natDegree_xDen_lt

/-- The composition of two isogenies is an isogeny, and degrees multiply. -/
theorem exists_comp (φ : Isogeny W₁ W₂) (ψ : Isogeny W₂ W₃) :
    ∃ χ : Isogeny W₁ W₃, χ.toAddMonoidHom = ψ.toAddMonoidHom.comp φ.toAddMonoidHom ∧
      χ.degree = φ.degree * ψ.degree :=
  ⟨φ.comp ψ, rfl, φ.degree_comp ψ⟩

/-- The composite of separable isogenies is separable: the Wronskian of the composite x-map is,
up to the factor `xDen` of the first isogeny, the Wronskian of the first x-map times the
homogenised composition of the Wronskian of the second (the chain rule). -/
theorem isSeparable_comp {φ : Isogeny W₁ W₂} {ψ : Isogeny W₂ W₃} (hφ : φ.IsSeparable)
    (hψ : ψ.IsSeparable) : (φ.comp ψ).IsSeparable := by
  obtain ⟨n, hn⟩ : ∃ n, ψ.xNum.natDegree = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos ψ.degree_pos).symm⟩
  have hd : ψ.xDen.natDegree ≤ n + 1 := by grind [natDegree_xDen_lt]
  have key := mul_wronskian_homogComp φ.xNum φ.xDen hn.le hd
  have hne : homogComp (derivative ψ.xNum * ψ.xDen - ψ.xNum * derivative ψ.xDen) (n + (n + 1))
      φ.xNum φ.xDen ≠ 0 := by
    refine homogComp_ne_zero hψ ?_ φ.xDen_ne_zero φ.natDegree_xDen_lt
    have h1 := natDegree_mul_le (p := derivative ψ.xNum) (q := ψ.xDen)
    have h2 := natDegree_mul_le (p := ψ.xNum) (q := derivative ψ.xDen)
    have h3 := natDegree_sub_le (derivative ψ.xNum * ψ.xDen) (ψ.xNum * derivative ψ.xDen)
    have h4 := natDegree_derivative_le ψ.xNum
    have h5 := natDegree_derivative_le ψ.xDen
    omega
  intro h
  simp only [comp, hn] at h
  rw [h, mul_zero] at key
  exact mul_ne_zero hφ hne key.symm

/-- The polynomial `xNum - c xDen` has the degree of the isogeny. -/
theorem natDegree_xNum_sub (φ : Isogeny W₁ W₂) (c : F) :
    (φ.xNum - C c * φ.xDen).natDegree = φ.degree :=
  natDegree_sub_eq_left_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_C_mul_le _ _) φ.natDegree_xDen_lt)

/-- The polynomial `xNum - c xDen` is not zero. -/
theorem xNum_sub_ne_zero (φ : Isogeny W₁ W₂) (c : F) : φ.xNum - C c * φ.xDen ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_xNum_sub]; exact φ.degree_pos)

/-- The roots of `xNum - c xDen` are the points where the x-map takes the value `c`. -/
theorem mem_roots_xNum_sub_iff (φ : Isogeny W₁ W₂) (c x : F) :
    x ∈ (φ.xNum - C c * φ.xDen).roots ↔ φ.xNum.eval x = c * φ.xDen.eval x := by
  rw [mem_roots (φ.xNum_sub_ne_zero c), IsRoot, eval_sub, eval_mul, eval_C, sub_eq_zero]

/-- Where `xNum = c xDen`, the denominator `xDen` does not vanish. -/
theorem eval_xDen_ne_zero_of_eq (φ : Isogeny W₁ W₂) {c r : F}
    (hr : φ.xNum.eval r = c * φ.xDen.eval r) : φ.xDen.eval r ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := φ.isCoprime
  have h1 : φ.xNum.eval r = 0 := by rw [hr, h0, mul_zero]
  have := congrArg (eval r) hab
  simp [h0, h1] at this

/-- The roots of `xNum - c xDen` are simple unless `c` is the value of the x-map at a root of
the Wronskian `xNum' xDen - xNum xDen'`. -/
theorem nodup_roots_xNum_sub (φ : Isogeny W₁ W₂) (h : φ.IsSeparable) {c : F}
    (hc : c ∉ (derivative φ.xNum * φ.xDen - φ.xNum * derivative φ.xDen).roots.toFinset.image
      (fun r => φ.xNum.eval r / φ.xDen.eval r)) :
    (φ.xNum - C c * φ.xDen).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  rw [count_roots]
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot (φ.xNum_sub_ne_zero c)).mp hlt
  simp only [IsRoot, eval_sub, eval_mul, eval_C, derivative_sub, derivative_mul, derivative_C,
    zero_mul, zero_add] at h1 h2
  have e1 : φ.xNum.eval r = c * φ.xDen.eval r := by linear_combination h1
  have e2 : (derivative φ.xNum).eval r = c * (derivative φ.xDen).eval r := by
    linear_combination h2
  have hg := φ.eval_xDen_ne_zero_of_eq e1
  apply hc
  rw [Finset.mem_image]
  refine ⟨r, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots h, IsRoot, eval_sub, eval_mul, eval_mul, e1, e2]
    ring
  · rw [div_eq_iff hg, e1]

/-- For `c` outside the values of the x-map at the roots of the Wronskian, `xNum - c xDen` has
`degree` distinct roots. -/
theorem card_roots_xNum_sub (φ : Isogeny W₁ W₂) [IsAlgClosed F] (h : φ.IsSeparable) {c : F}
    (hc : c ∉ (derivative φ.xNum * φ.xDen - φ.xNum * derivative φ.xDen).roots.toFinset.image
      (fun r => φ.xNum.eval r / φ.xDen.eval r)) :
    (φ.xNum - C c * φ.xDen).roots.toFinset.card = φ.degree := by
  rw [Multiset.toFinset_card_of_nodup (φ.nodup_roots_xNum_sub h hc),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_xNum_sub]

/-- For a point `Q` other than the origin, `P` maps to `Q` or `-Q` exactly when `P` is not the
origin and its x-coordinate is a root of `xNum - x(Q) xDen`. -/
theorem map_mem_pair_iff (φ : Isogeny W₁ W₂) {Q : W₂.Point} (hQ : Q ≠ 0) (P : W₁.Point) :
    φ.toAddMonoidHom P ∈ ({Q, -Q} : Set W₂.Point) ↔
      P ≠ 0 ∧ xCoord P ∈ (φ.xNum - C (xCoord Q) * φ.xDen).roots := by
  rw [mem_roots_xNum_sub_iff]
  constructor
  · intro hP
    have hne : φ.toAddMonoidHom P ≠ 0 := by
      rcases hP with hP | hP
      · rw [hP]; exact hQ
      · rw [Set.mem_singleton_iff.mp hP]; exact neg_ne_zero.mpr hQ
    refine ⟨fun h0 => hne (by simp [h0]), ?_⟩
    have hx : xCoord (φ.toAddMonoidHom P) = xCoord Q := by
      rcases hP with hP | hP
      · rw [hP]
      · rw [Set.mem_singleton_iff.mp hP, xCoord_neg]
    have := φ.map_x P hne
    rw [hx] at this
    exact this.symm
  · rintro ⟨hP0, hr⟩
    have hg := φ.eval_xDen_ne_zero_of_eq hr
    have hne : φ.toAddMonoidHom P ≠ 0 := fun h0 => hg ((φ.map_eq_zero_iff P hP0).mp h0)
    have hx : xCoord (φ.toAddMonoidHom P) = xCoord Q := by
      rw [φ.xCoord_map hne, div_eq_iff hg, hr]
    rcases eq_or_eq_neg_of_xCoord_eq hQ hne hx with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

/-- A separable isogeny of elliptic curves over an algebraically closed field has `degree`
kernel points.
Anchor: Silverman III.4.10(c); Washington Prop. 12.8. The proof counts a generic fibre: for all
but finitely many `Q`, the x-coordinates of the points over `Q` and `-Q` are the `degree`
distinct roots of `xNum - x(Q) xDen`, each carrying two points. -/
theorem card_kernel [IsAlgClosed F] [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (h : φ.IsSeparable) :
    Nat.card φ.kernel = φ.degree := by
  obtain ⟨Q, hQ, hQneg, hroots, htors⟩ : ∃ Q : W₂.Point, Q ≠ 0 ∧ Q ≠ -Q ∧
      (φ.xNum - C (xCoord Q) * φ.xDen).roots.toFinset.card = φ.degree ∧
      ∀ P : W₁.Point, P ≠ 0 → xCoord P ∈ (φ.xNum - C (xCoord Q) * φ.xDen).roots → P ≠ -P := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      ((derivative φ.xNum * φ.xDen - φ.xNum * derivative φ.xDen).roots.toFinset.image
          (fun r => φ.xNum.eval r / φ.xDen.eval r) ∪
        W₁.twoTorsionPolynomial.toPoly.roots.toFinset.image
          (fun r => φ.xNum.eval r / φ.xDen.eval r) ∪
        W₂.twoTorsionPolynomial.toPoly.roots.toFinset)
    simp only [Finset.mem_union, not_or] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    obtain ⟨Q, hQ, rfl⟩ := exists_xCoord_eq W₂ c
    refine ⟨Q, hQ, fun hQQ => hc3 ?_, φ.card_roots_xNum_sub h hc1, fun P hP hr hPP => hc2 ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots (twoTorsionPolynomial_toPoly_ne_zero W₂)]
      exact eval_twoTorsionPolynomial_of_eq_neg hQ hQQ
    · have e := (φ.mem_roots_xNum_sub_iff _ _).mp hr
      rw [Finset.mem_image]
      refine ⟨xCoord P, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots (twoTorsionPolynomial_toPoly_ne_zero W₁)]
        exact eval_twoTorsionPolynomial_of_eq_neg hP hPP
      · rw [div_eq_iff (φ.eval_xDen_ne_zero_of_eq e), e]
  -- the preimage of `{Q, -Q}` is the set of the points `±P` over the roots of
  -- `xNum - x(Q) xDen`, two for each root
  have hpre : Nat.card (φ.toAddMonoidHom ⁻¹' {Q, -Q}) = 2 * φ.degree := by
    set R := (φ.xNum - C (xCoord Q) * φ.xDen).roots.toFinset with hR
    choose pt hpt0 hptx using fun r : F => exists_xCoord_eq W₁ r
    let e : R × Bool → W₁.Point := fun rb => if rb.2 then pt rb.1 else -pt rb.1
    have hxe : ∀ rb, xCoord (e rb) = rb.1 := by
      rintro ⟨r, b⟩
      cases b <;> simp [e, hptx]
    have he0 : ∀ rb, e rb ≠ 0 := by
      rintro ⟨r, b⟩
      cases b <;> simp [e, hpt0]
    have hinj : Function.Injective e := by
      rintro ⟨r, b⟩ ⟨r', b'⟩ hee
      have hr : r = r' := Subtype.ext (by simpa [hxe] using congrArg xCoord hee)
      subst hr
      have hne : pt r ≠ -pt r :=
        htors _ (hpt0 _) (by rw [hptx]; exact Multiset.mem_toFinset.mp r.2)
      cases b <;> cases b'
      · rfl
      · exact absurd (by simpa [e] using hee.symm) hne
      · exact absurd (by simpa [e] using hee) hne
      · rfl
    have hrange : Set.range e = φ.toAddMonoidHom ⁻¹' {Q, -Q} := by
      ext P
      rw [Set.mem_preimage, φ.map_mem_pair_iff hQ]
      constructor
      · rintro ⟨rb, rfl⟩
        exact ⟨he0 rb, by rw [hxe]; exact Multiset.mem_toFinset.mp rb.1.2⟩
      · rintro ⟨hP0, hr⟩
        have hmem : xCoord P ∈ R := Multiset.mem_toFinset.mpr hr
        rcases eq_or_eq_neg_of_xCoord_eq (hpt0 (xCoord P)) hP0 (hptx _).symm with h' | h'
        · exact ⟨(⟨xCoord P, hmem⟩, true), by simp only [e, ↓reduceIte]; exact h'.symm⟩
        · exact ⟨(⟨xCoord P, hmem⟩, false), by
            simp only [e, Bool.false_eq_true, ↓reduceIte]; exact h'.symm⟩
    rw [← hrange, Nat.card_range_of_injective hinj, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool, hroots]
    ring
  -- `P ↦ -P` is a bijection between the fibres over `Q` and `-Q`, which are disjoint
  have hfib : Nat.card (φ.toAddMonoidHom ⁻¹' {Q}) = φ.degree := by
    have hfin : Finite (φ.toAddMonoidHom ⁻¹' {Q, -Q}) :=
      Nat.finite_of_card_ne_zero (by have := φ.degree_pos; omega)
    have hunion : φ.toAddMonoidHom ⁻¹' {Q, -Q} =
        φ.toAddMonoidHom ⁻¹' {Q} ∪ φ.toAddMonoidHom ⁻¹' {-Q} := by
      ext P; simp
    have hdisj : Disjoint (φ.toAddMonoidHom ⁻¹' {Q}) (φ.toAddMonoidHom ⁻¹' {-Q}) := by
      rw [Set.disjoint_left]
      intro P h1 h2
      exact hQneg ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    have hfin2 : Finite (φ.toAddMonoidHom ⁻¹' {Q} ∪ φ.toAddMonoidHom ⁻¹' {-Q} : Set W₁.Point) := by
      rw [← hunion]; exact hfin
    have hfinU := Set.finite_union.mp (Set.toFinite
      (φ.toAddMonoidHom ⁻¹' {Q} ∪ φ.toAddMonoidHom ⁻¹' {-Q} : Set W₁.Point))
    have hneg : Nat.card (φ.toAddMonoidHom ⁻¹' {-Q}) = Nat.card (φ.toAddMonoidHom ⁻¹' {Q}) := by
      refine Nat.card_congr
        { toFun := fun P => ⟨-P.1, by
            have h := P.2
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at h ⊢
            simp [h]⟩
          invFun := fun P => ⟨-P.1, by
            have h := P.2
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at h ⊢
            simp [h]⟩
          left_inv := fun P => by simp
          right_inv := fun P => by simp }
    rw [hunion, Nat.card_coe_set_eq,
      Set.ncard_union_eq hdisj hfinU.1 hfinU.2] at hpre
    simp only [Nat.card_coe_set_eq] at hneg ⊢
    omega
  -- a nonempty fibre is a coset of the kernel
  have hcoset : Nat.card (φ.toAddMonoidHom ⁻¹' {Q}) = Nat.card φ.kernel := by
    have hpos : 0 < Nat.card (φ.toAddMonoidHom ⁻¹' {Q}) := by have := φ.degree_pos; omega
    obtain ⟨⟨P₀, hP₀⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    refine Nat.card_congr
      { toFun := fun P => ⟨P.1 - P₀, by
          have h1 : φ.toAddMonoidHom P.1 = Q := P.2
          have h2 : φ.toAddMonoidHom P₀ = Q := hP₀
          simp [kernel, h1, h2]⟩
        invFun := fun K => ⟨K.1 + P₀, by
          have h1 : φ.toAddMonoidHom K.1 = 0 := K.2
          have h2 : φ.toAddMonoidHom P₀ = Q := hP₀
          simp [h1, h2]⟩
        left_inv := fun P => by simp
        right_inv := fun K => by simp }
  omega

end Isogeny

end CatCrypt.EllipticCurve
