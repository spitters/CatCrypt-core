/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyAgreement.Curve25519LadderU

/-!
# The x-only ladder on a Montgomery curve at a point of order a power of two

For a Montgomery curve `montgomeryW A` over a field of characteristic other than `2` with
`A ^ 2 ≠ 4` and `4 * a24 = A + 2`, and a point `P ≠ 0` with `(2 ^ f) • P = 0` and nonzero
x-coordinate, the field-level ladder `xladderFold a24 (xProjW A P) bits` never meets a
degenerate step, and its state is a nonzero multiple of the projective x-coordinates of
`(k • P, (k + 1) • P)`, `k = bitsToNat bits`. The statements generalise
`curve25519_LadderNondeg` and `xladderFold_projMul`, which fix the field and the curve.

## Nondegeneracy

`xdbl` is nondegenerate at the projective x-coordinate of every point when `A ^ 2 ≠ 4`
(`montgomeryW_xdbl_nondeg`). The differential addition of the ladder is nondegenerate at every
scalar `n` (`montgomeryW_xdadd_ladder_nondeg`): a degenerate output forces
`(n + 1) • P = ± n • P`, hence `P = 0` or `(2 * n + 1) • P = 0`, and `2 * n + 1` is coprime
to the order `2 ^ f` of `P`.

## Main results

* `montgomeryW_LadderNondeg` — ladder nondegeneracy for every list of bits
* `montgomeryW_xladderFold_projMul` — the ladder state is a nonzero multiple of the projective
  x-coordinates of `(k • P, (k + 1) • P)`
* `montgomeryW_xladderFold_ratio` — the first component has the ratio `X * Z⁻¹` of
  `k • P`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ECC

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F]

/-! ## Nondegeneracy -/

omit [DecidableEq F] in
/-- The projective x-coordinate of every point is nondegenerate. -/
theorem montgomeryW_xProj_nondeg (A : F) (Q : (montgomeryW A).toAffine.Point) :
    (xProjW A Q).1 ≠ 0 ∨ (xProjW A Q).2 ≠ 0 := by
  obtain (_ | ⟨x, y, h⟩) := Q
  · simp
  · simp

omit [DecidableEq F] in
/-- The sixteenfold `a24` and its shift are nonzero when the curve is nonsingular. -/
theorem sixteen_a24_ne_zero (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) : 16 * a24 ≠ 0 ∧ 16 * a24 - 16 ≠ 0 := by
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  constructor
  · intro h
    apply hA
    grind
  · intro h
    apply hA
    grind

omit [DecidableEq F] in
/-- **`xdbl` is nondegenerate at every point** of a nonsingular Montgomery curve. -/
theorem montgomeryW_xdbl_nondeg (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) (Q : (montgomeryW A).toAffine.Point) :
    (xdbl a24 (xProjW A Q)).1 ≠ 0 ∨ (xdbl a24 (xProjW A Q)).2 ≠ 0 := by
  have hs := sixteen_a24_ne_zero h2 hA h24
  obtain (_ | ⟨x, y, h⟩) := Q
  · left
    simp [xdbl_one_zero]
  · simp only [xProjW_some]
    by_cases hx : (xdbl a24 (x, 1)).1 = 0
    · right
      have hsub : x ^ 2 - 1 = 0 := by
        rw [xdbl_numerator] at hx
        exact (pow_eq_zero_iff (by norm_num)).mp hx
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hsub
      rcases mul_eq_zero.mp hfac with h1 | h1
      · rw [sub_eq_zero.mp h1, xdbl_one_one]
        exact hs.1
      · rw [add_eq_zero_iff_eq_neg.mp h1, xdbl_neg_one_one]
        exact hs.2
    · left
      exact hx

omit [DecidableEq F] in
/-- A point other than the identity is `some x y _`, and its projective x-coordinate is
`(x, 1)`. -/
theorem xProjW_snd_eq_one {A : F} {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0) :
    (xProjW A P).2 = 1 := by
  obtain (_ | ⟨x, y, h⟩) := P
  · exact absurd rfl hP
  · simp

omit [DecidableEq F] in
/-- Two points other than the identity with the same x-coordinate are equal or opposite. -/
theorem eq_or_eq_neg_of_xProjW_fst_eq {A : F} {P Q : (montgomeryW A).toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : (xProjW A P).1 = (xProjW A Q).1) : P = Q ∨ P = -Q := by
  obtain (_ | ⟨x, y, hxy⟩) := P
  · exact absurd rfl hP
  obtain (_ | ⟨x', y', hxy'⟩) := Q
  · exact absurd rfl hQ
  simp only [xProjW_some] at h
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 h with hy | hy
  · left; subst h; subst hy; rfl
  · right
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [h, hy]

/-- A point of order dividing `2 ^ f` with `(2 * n + 1) • P = 0` is the identity. -/
theorem eq_zero_of_two_pow_nsmul_of_odd_nsmul {G : Type*} [AddGroup G] {P : G} {f : ℕ}
    (hord : (2 ^ f) • P = 0) (n : ℕ) (h : (2 * n + 1) • P = 0) : P = 0 := by
  have hd1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hord
  have hd2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  have hcop : Nat.Coprime (2 * n + 1) (2 ^ f) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hd := Nat.dvd_gcd hd1 hd2
  rw [Nat.Coprime.gcd_eq_one hcop.symm] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

omit [DecidableEq F] in
/-- The second component of `xdadd` at affine inputs. -/
theorem xdadd_snd_one (x0 x1 u : F) :
    (xdadd (x0, 1) (x1, 1) (u, 1)).2 = u * (2 * (x0 - x1)) ^ 2 := by
  simp only [xdadd]; ring

/-- **The differential addition of the ladder is nondegenerate at every scalar**, for a
difference `P` of order a power of two with nonzero x-coordinate. -/
theorem montgomeryW_xdadd_ladder_nondeg (h2 : (2 : F) ≠ 0) {A : F} {f : ℕ}
    {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0) (hu : (xProjW A P).1 ≠ 0)
    (hord : (2 ^ f) • P = 0) (n : ℕ) :
    (xdadd (xProjW A (n • P)) (xProjW A ((n + 1) • P)) (xProjW A P)).1 ≠ 0 ∨
    (xdadd (xProjW A (n • P)) (xProjW A ((n + 1) • P)) (xProjW A P)).2 ≠ 0 := by
  obtain ⟨xp, hxP⟩ : ∃ xp, xProjW A P = (xp, 1) := ⟨_, Prod.ext rfl (xProjW_snd_eq_one hP)⟩
  rw [hxP] at hu
  have hsucc : (n + 1) • P = n • P + P := succ_nsmul P n
  have h2u : (2 * xp) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero h2 hu)
  rcases em (n • P = 0) with h0 | h0
  · refine Or.inl ?_
    rw [hsucc, h0, zero_add, hxP, show (0 : (montgomeryW A).toAffine.Point) = .zero from rfl,
      xProjW_zero]
    intro h
    apply h2u
    simp only [xdadd] at h
    linear_combination h
  rcases em ((n + 1) • P = 0) with h1 | h1
  · refine Or.inl ?_
    have hneg : n • P = -P := eq_neg_of_add_eq_zero_left (hsucc ▸ h1)
    rw [h1, hneg, xProjW_neg, hxP, show (0 : (montgomeryW A).toAffine.Point) = .zero from rfl,
      xProjW_zero]
    intro h
    apply h2u
    simp only [xdadd] at h
    linear_combination h
  obtain ⟨x0, hx0⟩ : ∃ x, xProjW A (n • P) = (x, 1) := ⟨_, Prod.ext rfl (xProjW_snd_eq_one h0)⟩
  obtain ⟨x1, hx1⟩ : ∃ x, xProjW A ((n + 1) • P) = (x, 1) :=
    ⟨_, Prod.ext rfl (xProjW_snd_eq_one h1)⟩
  refine Or.inr ?_
  intro hc
  rw [hx0, hx1, hxP, xdadd_snd_one] at hc
  have hxeq : (xProjW A (n • P)).1 = (xProjW A ((n + 1) • P)).1 := by
    rw [hx0, hx1]
    rcases mul_eq_zero.mp hc with h | h
    · exact absurd h hu
    · rcases mul_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) with h' | h'
      · exact absurd h' h2
      · exact sub_eq_zero.mp h'
  rcases eq_or_eq_neg_of_xProjW_fst_eq h0 h1 hxeq with h' | h'
  · apply hP
    rw [hsucc] at h'
    simpa using h'
  · apply hP
    refine eq_zero_of_two_pow_nsmul_of_odd_nsmul hord n ?_
    rw [show 2 * n + 1 = n + (n + 1) by omega, add_nsmul, h', neg_add_cancel]

/-! ## The ladder at a point of order a power of two -/

/-- Combined nondegeneracy over a list of bits: at every point of the ladder run the
intermediate projective outputs are nondegenerate. -/
def LadderNondegW (A a24 : F) (P : (montgomeryW A).toAffine.Point) (bits : List Bool) : Prop :=
  ∀ n ≤ bitsToNat bits,
    ((xdbl a24 (xProjW A (n • P))).1 ≠ 0 ∨ (xdbl a24 (xProjW A (n • P))).2 ≠ 0) ∧
    ((xdbl a24 (xProjW A ((n + 1) • P))).1 ≠ 0 ∨
      (xdbl a24 (xProjW A ((n + 1) • P))).2 ≠ 0) ∧
    ((xdadd (xProjW A (n • P)) (xProjW A ((n + 1) • P))
        (xProjW A (n • P - (n + 1) • P))).1 ≠ 0 ∨
     (xdadd (xProjW A (n • P)) (xProjW A ((n + 1) • P))
        (xProjW A (n • P - (n + 1) • P))).2 ≠ 0)

/-- **Ladder nondegeneracy at a point of order a power of two**, for every list of bits. -/
theorem montgomeryW_LadderNondeg (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) {f : ℕ} {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0)
    (hu : (xProjW A P).1 ≠ 0) (hord : (2 ^ f) • P = 0) (bits : List Bool) :
    LadderNondegW A a24 P bits := by
  intro n _
  have hd : xProjW A (n • P - (n + 1) • P) = xProjW A P := by
    rw [show n • P - (n + 1) • P = -P by rw [succ_nsmul, sub_add_eq_sub_sub, sub_self, zero_sub]]
    exact xProjW_neg A P
  refine ⟨montgomeryW_xdbl_nondeg h2 hA h24 _, montgomeryW_xdbl_nondeg h2 hA h24 _, ?_⟩
  rw [hd]
  exact montgomeryW_xdadd_ladder_nondeg h2 hP hu hord n

/-- The ladder state is a nonzero multiple of the projective x-coordinates of
`(n • P, (n + 1) • P)`. -/
def XLadderInvMW (A : F) (P : (montgomeryW A).toAffine.Point) (n : ℕ)
    (st : (F × F) × (F × F)) : Prop :=
  ProjMul st.1 (xProjW A (n • P)) ∧ ProjMul st.2 (xProjW A ((n + 1) • P))

/-- `xdbl` of a nonzero multiple of `xProjW A Q` is a nonzero multiple of `xProjW A (Q + Q)`. -/
theorem projMul_xdbl_xProjW (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) {r : F × F} {Q : (montgomeryW A).toAffine.Point}
    (hr : ProjMul r (xProjW A Q)) : ProjMul (xdbl a24 r) (xProjW A (Q + Q)) :=
  (xdbl_projMul _ hr).trans (ProjMul.of_projEquiv (xdbl_spec_W h2 A a24 h24 Q)
    (montgomeryW_xdbl_nondeg h2 hA h24 Q) (montgomeryW_xProj_nondeg A _))

/-- The differential addition step of the ladder at the difference `P`. -/
theorem projMul_xdadd_xProjW (h2 : (2 : F) ≠ 0) {A : F} {f : ℕ}
    {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0) (hu : (xProjW A P).1 ≠ 0)
    (hord : (2 ^ f) • P = 0) (n : ℕ) {r s : F × F} (hr : ProjMul r (xProjW A (n • P)))
    (hs : ProjMul s (xProjW A ((n + 1) • P))) :
    ProjMul (xdadd r s (xProjW A P)) (xProjW A (n • P + (n + 1) • P)) := by
  have hd : xProjW A (n • P - (n + 1) • P) = xProjW A P := by
    rw [show n • P - (n + 1) • P = -P by rw [succ_nsmul, sub_add_eq_sub_sub, sub_self, zero_sub]]
    exact xProjW_neg A P
  have hspec := xdadd_spec_W h2 A (n • P) ((n + 1) • P)
  rw [hd] at hspec
  exact (xdadd_projMul _ hr hs).trans (ProjMul.of_projEquiv hspec
    (montgomeryW_xdadd_ladder_nondeg h2 hP hu hord n) (montgomeryW_xProj_nondeg A _))

/-- One ladder step preserves the invariant up to nonzero multiples. -/
theorem montgomeryW_xladderStep_invM (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) {f : ℕ} {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0)
    (hu : (xProjW A P).1 ≠ 0) (hord : (2 ^ f) • P = 0) (n : ℕ) (st : (F × F) × (F × F))
    (b : Bool) (h : XLadderInvMW A P n st) :
    XLadderInvMW A P (2 * n + (if b then 1 else 0)) (xladderStep a24 (xProjW A P) st b) := by
  obtain ⟨h0, h1⟩ := h
  have hadd := projMul_xdadd_xProjW h2 hP hu hord n h0 h1
  cases b
  · refine ⟨?_, ?_⟩
    · change ProjMul (xdbl a24 st.1) (xProjW A ((2 * n + 0) • P))
      rw [show (2 * n + 0) • P = n • P + n • P by rw [Nat.add_zero, two_mul, add_nsmul]]
      exact projMul_xdbl_xProjW h2 hA h24 h0
    · change ProjMul (xdadd st.1 st.2 _) (xProjW A ((2 * n + 0 + 1) • P))
      rw [show (2 * n + 0 + 1) • P = n • P + (n + 1) • P by
        rw [Nat.add_zero, show 2 * n + 1 = n + (n + 1) by omega, add_nsmul]]
      exact hadd
  · refine ⟨?_, ?_⟩
    · change ProjMul (xdadd st.1 st.2 _) (xProjW A ((2 * n + 1) • P))
      rw [show (2 * n + 1) • P = n • P + (n + 1) • P by
        rw [show 2 * n + 1 = n + (n + 1) by omega, add_nsmul]]
      exact hadd
    · change ProjMul (xdbl a24 st.2) (xProjW A ((2 * n + 1 + 1) • P))
      rw [show (2 * n + 1 + 1) • P = (n + 1) • P + (n + 1) • P by
        rw [show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega, add_nsmul]]
      exact projMul_xdbl_xProjW h2 hA h24 h1

/-- **The ladder state is a nonzero multiple of the projective x-coordinates** of
`(k • P, (k + 1) • P)`, `k = bitsToNat bits`, for a point of order a power of two with nonzero
x-coordinate. -/
theorem montgomeryW_xladderFold_projMul (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) {f : ℕ} {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0)
    (hu : (xProjW A P).1 ≠ 0) (hord : (2 ^ f) • P = 0) (bits : List Bool) :
    XLadderInvMW A P (bitsToNat bits) (xladderFold a24 (xProjW A P) bits) := by
  induction bits with
  | nil =>
      refine ⟨?_, ?_⟩
      · change ProjMul (1, 0) (xProjW A (0 • P))
        rw [zero_nsmul, show (0 : (montgomeryW A).toAffine.Point) = .zero from rfl, xProjW_zero]
        exact ProjMul.refl _
      · change ProjMul _ (xProjW A ((0 + 1) • P))
        rw [zero_add, one_nsmul]
        exact ProjMul.refl _
  | cons b bs ih => exact montgomeryW_xladderStep_invM h2 hA h24 hP hu hord _ _ b ih

/-- **The x-only ladder computes the x-coordinate of every multiple**: the first component
`(X, Z)` of the ladder has the ratio `X * Z⁻¹` of `xProjW A (k • P)`. -/
theorem montgomeryW_xladderFold_ratio (h2 : (2 : F) ≠ 0) {A a24 : F} (hA : A ^ 2 ≠ 4)
    (h24 : 4 * a24 = A + 2) {f : ℕ} {P : (montgomeryW A).toAffine.Point} (hP : P ≠ 0)
    (hu : (xProjW A P).1 ≠ 0) (hord : (2 ^ f) • P = 0) (bits : List Bool) :
    (xladderFold a24 (xProjW A P) bits).1.1 * (xladderFold a24 (xProjW A P) bits).1.2⁻¹ =
      (xProjW A (bitsToNat bits • P)).1 * (xProjW A (bitsToNat bits • P)).2⁻¹ :=
  (montgomeryW_xladderFold_projMul h2 hA h24 hP hu hord bits).1.ratio_eq

end CatCrypt.Crypto.ECC
