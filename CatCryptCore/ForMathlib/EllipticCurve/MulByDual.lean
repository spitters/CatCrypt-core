/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.EllipticCurve.VeluGeneral
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-!
# Multiplication by an integer as an isogeny

The multiplication-by-`n` map of an elliptic curve `W` over a field `F`, for `n ≠ 0`, is an
isogeny `W → W` whose x-map is `Φ_n / ΨSq_n`, the quotient of Mathlib's division polynomials,
of degree `n ^ 2`; it is separable when `n` is not zero in `F`.

## Main definitions

* `MulFormula F`: the multiplication formula of Washington Thm 3.6 and Cor. 3.7 over every
  extension of `F`, as a proposition. It is an assumption, not proved here.
* `SeparableFactor F`: Silverman III.4.11, factoring an isogeny through a separable isogeny
  whose kernel is contained in its kernel, as a proposition. It is an assumption, not proved
  here.
* `mulBy W hM n hn`: the isogeny of multiplication by `n`, under `MulFormula F`.

## Main results

* `isCoprime_Φ_ΨSq`: `Φ_n` and `ΨSq_n` are coprime.
* `xCoord_zsmul`: the x-coordinate of `n • P` is `Φ_n(x) / ΨSq_n(x)`.
* `zsmul_eq_zero_iff_ΨSq`: a point other than the origin is `n`-torsion exactly at a root of
  `ΨSq_n`.
* `isSeparable_mulBy`: multiplication by `n` is separable when `(n : F) ≠ 0`.
* `Isogeny.exists_mulBy`: multiplication by `n` is an isogeny of degree `n.natAbs ^ 2`.
* `Isogeny.exists_dual`: a separable isogeny `φ` over an algebraically closed field has a dual
  `φ̂` of the same degree with `φ̂ ∘ φ = [deg φ]`.

The theorems from `xCoord_zsmul` on take `MulFormula F` as a hypothesis, and
`Isogeny.exists_dual` also takes `SeparableFactor F`.

## References

* L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, Lemma 3.5, Thm 3.6,
  Cor. 3.7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.4.11, III.6.1, III.6.2,
  Exercise 3.7.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

universe u

namespace CatCrypt.EllipticCurve

variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

omit [DecidableEq F] in
/-- The denominator `ΨSq_n` of the x-map of multiplication by `n ≠ 0` has degree less than
the numerator `Φ_n`. -/
theorem natDegree_ΨSq_lt_Φ {n : ℤ} (hn : n ≠ 0) :
    (WeierstrassCurve.ΨSq W n).natDegree < (WeierstrassCurve.Φ W n).natDegree := by
  have h1 := WeierstrassCurve.natDegree_ΨSq_le W n
  have h2 := Int.natAbs_pos.mpr hn
  rw [WeierstrassCurve.natDegree_Φ]
  have h3 : 0 < n.natAbs ^ 2 := by positivity
  omega

variable (F) in
/-- The multiplication formula over every extension `K` of `F` (Washington Thm 3.6 and
Cor. 3.7), in its x-coordinate form: for a point `P` of an elliptic curve over `K` with
`n • P` not the origin, the x-coordinate of `n • P` is `Φ_n(x) / ΨSq_n(x)` at the
x-coordinate `x` of `P`, and a point other than the origin is `n`-torsion exactly at a root
of `ΨSq_n = ψ_n ^ 2`. The y-coordinate `ω_n / ψ_n ^ 3` of the formula is not stated, since
Mathlib defines no `ω_n`. This proposition is an assumption and is not proved here; it enters
as a hypothesis of the theorems that use it. -/
def MulFormula : Prop :=
  ∀ (K : Type u) [Field K] [Algebra F K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
    [W.IsElliptic] (n : ℤ) (P : W.Point),
    (n • P ≠ 0 → xCoord (n • P) * (WeierstrassCurve.ΨSq W n).eval (xCoord P) =
      (WeierstrassCurve.Φ W n).eval (xCoord P)) ∧
    (P ≠ 0 → (n • P = 0 ↔ (WeierstrassCurve.ΨSq W n).eval (xCoord P) = 0))

variable [W.IsElliptic]

/-- The x-coordinate of `n • P`, where `n • P` is not the origin, is `Φ_n(x) / ΨSq_n(x)` at
the x-coordinate `x` of `P` (Washington Thm 3.6), under `MulFormula F`. -/
theorem xCoord_zsmul (hM : MulFormula F) (n : ℤ) (P : W.Point) (hP : n • P ≠ 0) :
    xCoord (n • P) * (WeierstrassCurve.ΨSq W n).eval (xCoord P) =
      (WeierstrassCurve.Φ W n).eval (xCoord P) :=
  (hM F W n P).1 hP

/-- A point other than the origin is `n`-torsion exactly when its x-coordinate is a root of
`ΨSq_n` (Washington Cor. 3.7), under `MulFormula F`. -/
theorem zsmul_eq_zero_iff_ΨSq (hM : MulFormula F) (n : ℤ) (P : W.Point) (hP : P ≠ 0) :
    n • P = 0 ↔ (WeierstrassCurve.ΨSq W n).eval (xCoord P) = 0 :=
  (hM F W n P).2 hP

omit [DecidableEq F] [W.IsElliptic] in
/-- The product `ΨSq_{n+1} ΨSq_{n-1}` is the square of the term `ψ_{n+1} ψ_{n-1}` of `Φ_n`. -/
theorem ΨSq_add_one_mul_ΨSq_sub_one (n : ℤ) :
    WeierstrassCurve.ΨSq W (n + 1) * WeierstrassCurve.ΨSq W (n - 1) =
      (WeierstrassCurve.preΨ W (n + 1) * WeierstrassCurve.preΨ W (n - 1) *
        if Even n then 1 else WeierstrassCurve.Ψ₂Sq W) ^ 2 := by
  by_cases h : Even n
  · have h1 : ¬Even (n + 1) := Int.even_add_one.not.mpr (not_not.mpr h)
    have h2 : ¬Even (n - 1) := Int.even_sub_one.not.mpr (not_not.mpr h)
    simp only [WeierstrassCurve.ΨSq, h, h1, h2, ↓reduceIte]
    ring
  · have h1 : Even (n + 1) := Int.even_add_one.mpr h
    have h2 : Even (n - 1) := Int.even_sub_one.mpr h
    simp only [WeierstrassCurve.ΨSq, h, h1, h2, ↓reduceIte]
    ring

omit [DecidableEq F] in
/-- The division polynomials `Φ_n` and `ΨSq_n` of an elliptic curve are coprime
(Washington Lemma 3.5 and the proof of Thm 3.6), under `MulFormula F`. A common root over the
algebraic closure is the x-coordinate of a point that is `n`-torsion and `(n + 1)`- or
`(n - 1)`-torsion, hence the origin. -/
theorem isCoprime_Φ_ΨSq (hM : MulFormula F) (n : ℤ) :
    IsCoprime (WeierstrassCurve.Φ W n) (WeierstrassCurve.ΨSq W n) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using isCoprime_one_left
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F)]
  intro z
  by_contra! h
  obtain ⟨hΦ, hΨ⟩ := h
  let WK : WeierstrassCurve.Affine (AlgebraicClosure F) := W.map (algebraMap F _)
  have hz : ∀ m, (WeierstrassCurve.ΨSq WK m).eval z = aeval z (WeierstrassCurve.ΨSq W m) := by
    intro m
    rw [show WK = W.map (algebraMap F _) from rfl, WeierstrassCurve.map_ΨSq,
      eval_map_algebraMap]
  obtain ⟨P, hP0, hPx⟩ := exists_xCoord_eq WK z
  have hnP : n • P = 0 := ((hM _ WK n P).2 hP0).2 (by rw [hPx, hz]; exact hΨ)
  have hT : aeval z (WeierstrassCurve.ΨSq W (n + 1) * WeierstrassCurve.ΨSq W (n - 1)) = 0 := by
    have hΦ' := hΦ
    rw [WeierstrassCurve.Φ, map_sub, map_mul, hΨ, aeval_X, mul_zero, zero_sub,
      neg_eq_zero] at hΦ'
    rw [ΨSq_add_one_mul_ΨSq_sub_one, map_pow, hΦ', zero_pow two_ne_zero]
  have hm : ∃ m, (m = n + 1 ∨ m = n - 1) ∧ m • P = 0 := by
    rw [map_mul, mul_eq_zero] at hT
    rcases hT with h | h
    · exact ⟨n + 1, Or.inl rfl, ((hM _ WK _ P).2 hP0).2 (by rw [hPx, hz]; exact h)⟩
    · exact ⟨n - 1, Or.inr rfl, ((hM _ WK _ P).2 hP0).2 (by rw [hPx, hz]; exact h)⟩
  obtain ⟨m, hm, hmP⟩ := hm
  have : P = 0 := by
    rcases hm with rfl | rfl
    · simpa [add_zsmul, hnP] using hmP
    · simpa [sub_zsmul, hnP] using hmP
  exact hP0 this

/-- Multiplication by `n ≠ 0` on an elliptic curve, as an isogeny with x-map `Φ_n / ΨSq_n`. -/
noncomputable def mulBy (hM : MulFormula F) (n : ℤ) (hn : n ≠ 0) : Isogeny W W where
  toAddMonoidHom := zsmulAddGroupHom n
  xNum := WeierstrassCurve.Φ W n
  xDen := WeierstrassCurve.ΨSq W n
  isCoprime := isCoprime_Φ_ΨSq W hM n
  natDegree_xDen_lt := natDegree_ΨSq_lt_Φ W hn
  map_eq_zero_iff P hP := by simpa using zsmul_eq_zero_iff_ΨSq W hM n P hP
  map_x P hP := by simpa using xCoord_zsmul W hM n P (by simpa using hP)

/-- Multiplication by `n` is separable when `n` is not zero in `F`: the Wronskian
`Φ_n' ΨSq_n - Φ_n ΨSq_n'` has coefficient `n ^ 2` in degree `2 n ^ 2 - 2`. -/
theorem isSeparable_mulBy (hM : MulFormula F) {n : ℤ} (hn : (n : F) ≠ 0) :
    (mulBy W hM n (by rintro rfl; simp at hn)).IsSeparable := by
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at hn
  obtain ⟨m, hm⟩ : ∃ m, n.natAbs ^ 2 = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos (Int.natAbs_pos.mpr hn0) 2)).symm⟩
  have hΦd : (WeierstrassCurve.Φ W n).natDegree = m + 1 := by
    grind [WeierstrassCurve.natDegree_Φ]
  have hΦc : (WeierstrassCurve.Φ W n).coeff (m + 1) = 1 := by
    grind [WeierstrassCurve.coeff_Φ]
  have hSd : (WeierstrassCurve.ΨSq W n).natDegree ≤ m := by
    grind [WeierstrassCurve.natDegree_ΨSq_le]
  have hSc : (WeierstrassCurve.ΨSq W n).coeff m = (n : F) ^ 2 := by
    grind [WeierstrassCurve.coeff_ΨSq]
  have h1 : (derivative (WeierstrassCurve.Φ W n) * WeierstrassCurve.ΨSq W n).coeff (m + m) =
      (m + 1) * (n : F) ^ 2 := by
    rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_derivative_le _).trans (by omega)) hSd,
      coeff_derivative, hΦc, hSc]
    ring
  have h2 : (WeierstrassCurve.Φ W n * derivative (WeierstrassCurve.ΨSq W n)).coeff (m + m) =
      m * (n : F) ^ 2 := by
    rcases m with _ | k
    · simp [derivative_of_natDegree_zero (Nat.le_zero.mp hSd)]
    · rw [show k + 1 + (k + 1) = (k + 1 + 1) + k by omega,
        coeff_mul_add_eq_of_natDegree_le hΦd.le ((natDegree_derivative_le _).trans (by omega)),
        coeff_derivative, hΦc, hSc]
      push_cast
      ring
  intro h
  have h3 := congrArg (fun p => p.coeff (m + m)) h
  simp only [mulBy, coeff_sub, h1, h2, coeff_zero] at h3
  exact pow_ne_zero 2 hn (by linear_combination h3)

/-- Multiplication by `n ≠ 0` is an isogeny of an elliptic curve to itself, of degree
`n.natAbs ^ 2`. -/
theorem Isogeny.exists_mulBy (hM : MulFormula F) (n : ℤ) (hn : n ≠ 0) :
    ∃ φ : Isogeny W W, (∀ P, φ.toAddMonoidHom P = n • P) ∧ φ.degree = n.natAbs ^ 2 :=
  ⟨mulBy W hM n hn, fun _ => rfl, WeierstrassCurve.natDegree_Φ W n⟩

variable (F) in
/-- Factorisation through a separable isogeny over an algebraically closed field `F`
(Silverman III.4.11): if `φ : W₁ → W₂` is separable and its kernel is contained in the kernel
of `χ : W₁ → W₃`, then `χ = ψ ∘ φ` for an isogeny `ψ : W₂ → W₃`, which agrees with `χ`
after `φ` on points and whose composite with `φ` has the degree of `χ`. This proposition is
an assumption and is not proved here; it enters as a hypothesis of the theorems that use it. -/
def SeparableFactor [IsAlgClosed F] : Prop :=
  ∀ (W₁ W₂ W₃ : WeierstrassCurve.Affine F) [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (φ : Isogeny W₁ W₂) (χ : Isogeny W₁ W₃), φ.IsSeparable → φ.kernel ≤ χ.kernel →
    ∃ ψ : Isogeny W₂ W₃, (∀ P, ψ.toAddMonoidHom (φ.toAddMonoidHom P) = χ.toAddMonoidHom P) ∧
      (φ.comp ψ).degree = χ.degree

/-- The dual of a separable isogeny `φ` over an algebraically closed field (Silverman III.6.1):
an isogeny `φ̂` of the same degree with `φ̂ ∘ φ = [deg φ]`, under `MulFormula F` and
`SeparableFactor F`. The kernel of `φ` has order `deg φ`, so it lies in the kernel of
`[deg φ]`, which factors through `φ`. -/
theorem Isogeny.exists_dual [IsAlgClosed F] (hM : MulFormula F) (hS : SeparableFactor F)
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
    (hφ : φ.IsSeparable) :
    ∃ ψ : Isogeny W₂ W₁, ψ.degree = φ.degree ∧
      ∀ P, ψ.toAddMonoidHom (φ.toAddMonoidHom P) = φ.degree • P := by
  have hd := φ.degree_pos
  have hn : (φ.degree : ℤ) ≠ 0 := by omega
  have hcard := φ.card_kernel hφ
  have : Finite φ.kernel := Nat.finite_of_card_ne_zero (by omega)
  have hker : φ.kernel ≤ (mulBy W₁ hM φ.degree hn).kernel := by
    intro P hP
    have h := card_nsmul_eq_zero' (G := φ.kernel) (x := ⟨P, hP⟩)
    rw [hcard] at h
    have h' : φ.degree • P = 0 := by simpa using congrArg Subtype.val h
    simpa [mulBy, kernel] using h'
  obtain ⟨ψ, hψ, hdeg⟩ := hS W₁ W₂ W₁ φ _ hφ hker
  refine ⟨ψ, ?_, fun P => ?_⟩
  · have h2 : (mulBy W₁ hM φ.degree hn).degree = φ.degree ^ 2 := by
      simp [degree, mulBy]
    rw [degree_comp, h2, sq] at hdeg
    exact Nat.eq_of_mul_eq_mul_left hd hdeg
  · rw [hψ P]
    simp [mulBy]

end CatCrypt.EllipticCurve
