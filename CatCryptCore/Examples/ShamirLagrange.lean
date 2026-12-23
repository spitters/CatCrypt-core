/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Examples.INDCPA
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Shamir Secret Sharing over Party Lists, with List-Based Lagrange Interpolation

Shamir's `(t'+1, n)`-threshold secret sharing over `ZMod p` in the formulation of
the SSProve-Rocq example (Rosulek, The Joy of Cryptography, Theorem 3.13): the
random polynomial is sampled as an index `Fin (p ^ t')` and decoded by `natToPoly`
(base-`p` digits as coefficients), party `i : Fin n` receives the point
`(i + 1, f (i + 1))` (`makeShare`, `makeShares`), and the privacy game `SHARE`
returns the shares of `mL` or `mR` for a requested list of parties, or `[]` when
the list reaches the threshold. Lagrange interpolation is implemented over lists
of points (`lagrangeBasis`, `lagrangePoly`, `reconstruct`), and the privacy
coupling is the polynomial bijection `polyBij`, which adds `(mR - mL)` times the
Lagrange polynomial vanishing at the requested parties.

The module `CatCryptCore.Examples.ShamirSecretSharing` formalises the same scheme in a different
form: a polynomial is a secret together with a vector of free coefficients
(`shareVal`, `build`), the privacy game `PrivGame` reveals the shares at `t - 1`
arbitrary nonzero evaluation points, and the coupling translates the
coefficient vector. Both modules use the namespace
`CatCrypt.Examples.ShamirSecretSharing` and share no declaration name. The MPC
development (`CatCryptCore.Crypto.MPC.Config` and the modules above it) is stated
over the definitions of this module.

## Main Definitions

* `Word` - The field element type (ZMod p for prime p)
* `Share` - A share is a point (x, y) in the field
* `Party` - Party indices (Fin n)
* `makeShare` - Generate a share from a polynomial and party index
* `makeShares` - Generate shares for a set of parties
* `polyBij` - The bijection on polynomials used for the security proof
* `SHARE` - The privacy game, with its real and ideal instances
* `reconstruct` - Reconstruction of the secret by Lagrange interpolation at `0`

## Main results

* `sec_poly_bij` - The bijection preserves shares
* `bij_poly_bij` - The bijection is indeed bijective
* `SHARE_equiv` - The two security games are equivalent
* `unconditional_secrecy` - Perfect secrecy: zero advantage for all adversaries
* `reconstruct_correct` - Lagrange interpolation through enough shares recovers the secret

## References

* [Rosulek, The Joy of Cryptography, Theorem 3.13]
* [SSProve/Coq, theories/Crypt/examples/ShamirSecretSharing.v]
-/

@[expose] public section

namespace CatCrypt.Examples.ShamirSecretSharing

open CatCrypt.Core
open CatCrypt.Crypto
open CatCrypt.Prob
open CatCrypt.Relational
open Polynomial

open scoped ENNReal

/-! ## Field and Type Definitions -/

/-- The field of words/coefficients: ZMod p -/
abbrev Word (p : Nat) := ZMod p

/-- A share is a point (x, y) in the field -/
abbrev Share (p : Nat) := Word p × Word p

/-- Parties are indexed by Fin n -/
abbrev Party (n : Nat) := Fin n

/-- The actual threshold -/
abbrev threshold (t' : Nat) := t' + 1

/-! ## Polynomial Representation

We represent polynomials as finite types for CatCrypt sampling.
A polynomial of degree < t over ZMod p has p^t possible values
(t coefficients, each from ZMod p).
-/

/-- Number of polynomials of degree < t over ZMod p -/
def numPolys (p t : Nat) := p ^ t

/-- Index type for polynomials -/
abbrev PolyEnc (p t : Nat) := Fin (numPolys p t)

/-- PolyEnc is nonempty when p > 0 -/
instance (p t : Nat) [hp : Fact (Nat.Prime p)] : Nonempty (PolyEnc p t) := by
  unfold PolyEnc numPolys
  have hpos : 0 < p ^ t := Nat.pow_pos (Nat.Prime.pos hp.out)
  exact ⟨⟨0, hpos⟩⟩

/-- PolyEnc is a Fintype -/
instance (p t : Nat) : Fintype (PolyEnc p t) := Fin.fintype _

/-- Convert a natural number to a polynomial by reading coefficients in base p -/
noncomputable def natToPoly (p : Nat) [Fact (Nat.Prime p)] : Nat → Nat → Polynomial (ZMod p)
  | 0, _ => 0
  | t + 1, a =>
    let coef : ZMod p := a % p
    let rest := natToPoly p t (a / p)
    C coef + X * rest

/-- Convert a polynomial to a natural number -/
noncomputable def polyToNat (p : Nat) [Fact (Nat.Prime p)] : Nat → Polynomial (ZMod p) → Nat
  | 0, _ => 0
  | t + 1, q =>
    let coef := (q.coeff 0).val
    let rest := polyToNat p t (q.divX)
    rest * p + coef

/-- Recursion equation of `natToPoly`: the constant coefficient is `a` reduced mod `p` and
the remaining coefficients are decoded from `a / p`. -/
lemma natToPoly_succ_eq (p : Nat) [hp : Fact (Nat.Prime p)] (t a : Nat) :
    natToPoly p (t + 1) a = C ((a : ZMod p)) + X * natToPoly p t (a / p) := by
  simp only [natToPoly]
  congr 1
  simp only [ZMod.natCast_self, EuclideanDomain.mod_zero]

/-- Decoding `rest * p + coef` with `coef < p` yields constant coefficient `coef` and
higher coefficients decoded from `rest`. -/
lemma natToPoly_mul_add {p : Nat} [hp : Fact (Nat.Prime p)] (t rest coef : Nat)
    (hcoef : coef < p) :
    natToPoly p (t + 1) (rest * p + coef) = C ((coef : Nat) : ZMod p) + X * natToPoly p t rest := by
  rw [natToPoly_succ_eq]
  have h1 : ((rest * p : Nat) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hcoef_eq : ((rest * p + coef : Nat) : ZMod p) = ((coef : Nat) : ZMod p) := by
    rw [Nat.cast_add, h1, zero_add]
  have hdiv_eq : (rest * p + coef) / p = rest := by
    rw [Nat.add_comm, Nat.add_mul_div_right coef rest (Nat.Prime.pos hp.out), Nat.div_eq_zero_iff.mpr]
    · ring
    · right; exact hcoef
  simp only [hcoef_eq, hdiv_eq]

/-- Casting the representative `a.val` back into `ZMod p` returns `a`. -/
lemma ZMod_val_cast {p : Nat} [hp : Fact (Nat.Prime p)] (a : ZMod p) :
    ((a.val : Nat) : ZMod p) = a := by
  have hne : NeZero p := ⟨Nat.Prime.ne_zero hp.out⟩
  have h := @ZMod.natCast_val p (ZMod p) _ hne a
  simp only [ZMod.cast_id'] at h
  exact h

/-- For a positive number of digits, the constant coefficient of `natToPoly p t a` is `a` in
`ZMod p`. -/
lemma natToPoly_coeff_zero (p : Nat) [hp : Fact (Nat.Prime p)] (t a : Nat) (ht : t > 0) :
    (natToPoly p t a).coeff 0 = (a : ZMod p) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [natToPoly_succ_eq]
    simp [coeff_add]

/-- Removing the constant term of `natToPoly p (t + 1) a` gives the decoding of `a / p`
with `t` digits. -/
lemma natToPoly_divX (p : Nat) [hp : Fact (Nat.Prime p)] (t a : Nat) :
    (natToPoly p (t + 1) a).divX = natToPoly p t (a / p) := by
  rw [natToPoly_succ_eq]
  ext n
  simp [coeff_divX, coeff_add, coeff_X_mul]

/-- The zero polynomial is encoded as `0`. -/
lemma polyToNat_zero {p : Nat} [hp : Fact (Nat.Prime p)] (t : Nat) :
    polyToNat p t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [polyToNat, ih, divX_zero, coeff_zero]

/-- The encoding `polyToNat p t q` is smaller than `p ^ t`. -/
lemma polyToNat_bound {p : Nat} [hp : Fact (Nat.Prime p)] (t : Nat) (q : Polynomial (ZMod p)) :
    polyToNat p t q < p ^ t := by
  induction t generalizing q with
  | zero => simp [polyToNat]
  | succ t ih =>
    simp only [polyToNat, Nat.pow_succ]
    have hcoef : (q.coeff 0).val < p := ZMod.val_lt (q.coeff 0)
    have hrec : polyToNat p t q.divX < p ^ t := ih q.divX
    have hp_pos : 0 < p := Nat.Prime.pos hp.out
    -- Standard base-p digit argument:
    -- rest * p + coef < p^t * p when rest < p^t and coef < p
    -- This is the standard property of base-p representation
    have h := Nat.mul_add_lt_mul_of_lt_of_lt hrec hcoef
    -- h : p * polyToNat p t q.divX + (q.coeff 0).val < p ^ t * p
    -- Goal uses different mult order, so rewrite
    simp only [Nat.mul_comm p] at h
    exact h

/-- The number `0` decodes to the zero polynomial. -/
lemma natToPoly_zero {p : Nat} [hp : Fact (Nat.Prime p)] (t : Nat) :
    natToPoly p t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [natToPoly, ih]

/-- A polynomial of natural degree zero is annihilated by `divX`. -/
lemma divX_eq_zero_of_natDegree_eq_zero {R : Type*} [Semiring R] (q : Polynomial R)
    (hq : q.natDegree = 0) : q.divX = 0 := by
  ext n
  simp [coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 1)

/-- A polynomial of natural degree zero equals the constant polynomial of its constant
coefficient. -/
lemma eq_C_coeff_zero_of_natDegree_eq_zero {R : Type*} [Semiring R] (q : Polynomial R)
    (hq : q.natDegree = 0) : q = C (q.coeff 0) := by
  ext n
  cases n with
  | zero => simp [coeff_C_zero]
  | succ n =>
    simp
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Size bound for natToPoly -/
theorem natToPoly_degree_lt {p : Nat} [hp : Fact (Nat.Prime p)] (t a : Nat) :
    (natToPoly p t a).natDegree ≤ t - 1 ∨ t = 0 := by
  induction t generalizing a with
  | zero => right; rfl
  | succ t ih =>
    left
    rw [natToPoly_succ_eq]
    have hrec := ih (a / p)
    calc (C (a : ZMod p) + X * natToPoly p t (a / p)).natDegree
        ≤ max (C (a : ZMod p)).natDegree (X * natToPoly p t (a / p)).natDegree :=
          natDegree_add_le _ _
      _ ≤ max 0 (X * natToPoly p t (a / p)).natDegree := by simp
      _ = (X * natToPoly p t (a / p)).natDegree := by simp
      _ ≤ t := by
          by_cases hz : natToPoly p t (a / p) = 0
          · simp [hz]
          · rw [natDegree_X_mul hz]
            cases hrec with
            | inl h =>
              have hpos : t > 0 := by
                by_contra hc
                push Not at hc
                interval_cases t
                simp [natToPoly] at hz
              exact Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
                (Nat.lt_of_le_of_lt h (Nat.sub_lt hpos Nat.one_pos)) (Nat.le_refl t))
            | inr h =>
              simp [h, natToPoly] at hz

/-- Roundtrip property: natToPoly after polyToNat = id (for bounded polynomials) -/
theorem poly_nat_poly {p : Nat} [hp : Fact (Nat.Prime p)] (t : Nat) (q : Polynomial (ZMod p))
    (hq : q.natDegree < t) :
    natToPoly p t (polyToNat p t q) = q := by
  induction t generalizing q with
  | zero =>
    simp at hq
  | succ t ih =>
    simp only [polyToNat]
    have hcoef_lt : (q.coeff 0).val < p := ZMod.val_lt (q.coeff 0)
    rw [natToPoly_mul_add t (polyToNat p t q.divX) ((q.coeff 0).val) hcoef_lt]
    -- Case split on whether q.natDegree = 0
    by_cases hdeg : q.natDegree = 0
    · -- q is a constant polynomial
      have hdivX_zero : q.divX = 0 := divX_eq_zero_of_natDegree_eq_zero q hdeg
      have hq_eq : q = C (q.coeff 0) := eq_C_coeff_zero_of_natDegree_eq_zero q hdeg
      rw [hdivX_zero, polyToNat_zero, natToPoly_zero, mul_zero, add_zero, ZMod_val_cast]
      exact hq_eq.symm
    · -- q has degree ≥ 1
      have hdivX_deg : q.divX.natDegree < t := by
        rw [natDegree_divX_eq_natDegree_tsub_one]
        have hpos : q.natDegree ≥ 1 := Nat.one_le_iff_ne_zero.mpr hdeg
        omega
      rw [ih q.divX hdivX_deg]
      -- Goal: C (q.coeff 0).val + X * q.divX = q
      have hkey : q.divX * X + C (q.coeff 0) = q := divX_mul_X_add q
      calc C ((q.coeff 0).val : ZMod p) + X * q.divX
          = C (q.coeff 0) + X * q.divX := by rw [ZMod_val_cast]
        _ = C (q.coeff 0) + q.divX * X := by ring
        _ = q.divX * X + C (q.coeff 0) := by ring
        _ = q := hkey

/-- Roundtrip property: polyToNat after natToPoly = id (for bounded naturals) -/
theorem nat_poly_nat {p : Nat} [hp : Fact (Nat.Prime p)] (t a : Nat) (ha : a < p ^ t) :
    polyToNat p t (natToPoly p t a) = a := by
  induction t generalizing a with
  | zero =>
    simp only [Nat.pow_zero, Nat.lt_one_iff] at ha
    simp [polyToNat, ha]
  | succ t ih =>
    simp only [polyToNat]
    rw [natToPoly_divX, natToPoly_coeff_zero p (t + 1) a (Nat.succ_pos t)]
    -- Goal: polyToNat p t (natToPoly p t (a / p)) * p + (↑a : ZMod p).val = a
    have ha_div : a / p < p ^ t := by
      have hp_pos : 0 < p := Nat.Prime.pos hp.out
      rw [Nat.pow_succ, Nat.mul_comm] at ha
      exact Nat.div_lt_of_lt_mul ha
    rw [ih (a / p) ha_div]
    -- Goal: a / p * p + (↑a : ZMod p).val = a
    have hval : (a : ZMod p).val = a % p := ZMod.val_natCast p a
    rw [hval]
    exact Nat.div_add_mod' a p

/-! ## Party to Field Element Conversion

Each party i gets shares at evaluation point i+1 (avoiding 0, which is the secret).
-/

/-- Convert a party index to a field element (evaluation point).
    Party i evaluates at point i+1 to avoid 0 (where the secret is). -/
def partyToWord (p n : Nat) [Fact (Nat.Prime p)] (x : Party n) : Word p :=
  (x.val + 1 : Nat)

/-- The evaluation point is never zero -/
theorem partyToWord_ne_zero {p n : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (x : Party n) : partyToWord p n x ≠ 0 := by
  intro heq
  unfold partyToWord at heq
  rw [ZMod.natCast_eq_zero_iff] at heq
  -- heq : p ∣ x.val + 1
  -- x.val + 1 ∈ [1, n] and n < p, so x.val + 1 < p
  -- But p | (x.val + 1) and 0 < x.val + 1 < p is impossible
  have hbound : x.val + 1 ≤ n := Nat.succ_le_of_lt x.isLt
  have hlt_p : x.val + 1 < p := Nat.lt_of_le_of_lt hbound hn_lt_p
  have hpos : 0 < x.val + 1 := Nat.succ_pos _
  exact Nat.not_dvd_of_pos_of_lt hpos hlt_p heq

/-- partyToWord is injective when n < p -/
theorem partyToWord_injective {p n : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) : Function.Injective (partyToWord p n) := by
  intro a b hab
  unfold partyToWord at hab
  -- hab : (a.val + 1 : ZMod p) = (b.val + 1 : ZMod p)
  -- Since a.val + 1, b.val + 1 ∈ [1, n] and n < p, they are both < p
  -- So the ZMod equality implies the Nat equality
  have ha_bound : a.val + 1 < p := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt a.isLt) hn_lt_p
  have hb_bound : b.val + 1 < p := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt b.isLt) hn_lt_p
  have heq : (a.val + 1) % p = (b.val + 1) % p := by
    have h1 : ((a.val + 1 : Nat) : ZMod p).val = (a.val + 1) % p := ZMod.val_natCast p (a.val + 1)
    have h2 : ((b.val + 1 : Nat) : ZMod p).val = (b.val + 1) % p := ZMod.val_natCast p (b.val + 1)
    rw [← h1, ← h2, hab]
  rw [Nat.mod_eq_of_lt ha_bound, Nat.mod_eq_of_lt hb_bound] at heq
  exact Fin.ext (Nat.succ_injective heq)

/-! ## Share Generation -/

/-- Create a share for party x from polynomial q.
    The share is (partyToWord x, q(partyToWord x)). -/
noncomputable def makeShare (p n : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (q : Polynomial (ZMod p)) (x : Party n) : Share p :=
  let pt := partyToWord p n x
  (pt, q.eval pt)

/-- Create shares for a list of parties.
    We first set the constant term to the secret m, then evaluate.
    The polynomial q represents the non-constant coefficients. -/
noncomputable def makeShares (p n : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (m : Word p) (q : Polynomial (ZMod p)) (parties : List (Party n)) : List (Share p) :=
  let fullPoly := C m + X * q  -- f(x) = m + x * q(x), so f(0) = m
  parties.map (makeShare p n fullPoly)

/-! ## Lagrange Interpolation

We define a simplified Lagrange interpolation for our purposes.
-/

/-- Points for Lagrange interpolation: (0, secret) followed by the shares. -/
noncomputable def lagrangePoints {p : Nat} [Fact (Nat.Prime p)]
    (secret : Word p) (shares : List (Share p)) : List (Word p × Word p) :=
  (0, secret) :: shares

/-- Lagrange basis polynomial: the polynomial that is 1 at x_i and 0 at other x_j.
    Simplified version using list fold. -/
noncomputable def lagrangeBasis (F : Type*) [Field F] [DecidableEq F]
    (xs : List F) (xi : F) : Polynomial F :=
  xs.foldl (fun acc xj =>
    if xj = xi then acc
    else acc * (C (xi - xj)⁻¹ * (X - C xj))
  ) 1

/-- Lagrange interpolation polynomial through given points.
    Simplified version that constructs the interpolating polynomial. -/
noncomputable def lagrangePoly (F : Type*) [Field F] [DecidableEq F]
    (points : List (F × F)) : Polynomial F :=
  let xs := points.map Prod.fst
  points.foldl (fun acc (xi, yi) =>
    acc + C yi * lagrangeBasis F xs xi
  ) 0

/-! ## Zero Points Helper

Points with y-coordinate 0, used in the bijection construction.
-/

/-- Given a list of x-coordinates, create points (x, 0). -/
def zeroPoints (F : Type*) [Zero F] (xs : List F) : List (F × F) :=
  xs.map fun x => (x, 0)

/-! ## The Polynomial Bijection

This is the key construction for the security proof.
Given shares for secret m, we construct a bijection that maps
the underlying polynomial q to a polynomial q' such that
shares for secret m' with q' equal shares for secret m with q.
-/

/-- The polynomial bijection: given shares for m, compute the polynomial
    that would give the same shares but for secret m'. -/
noncomputable def polyBij (p n : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (parties : List (Party n)) (m m' : Word p) (q : Polynomial (ZMod p)) :
    Polynomial (ZMod p) :=
  let shares := makeShares p n m q parties
  let g  := lagrangePoly (ZMod p) (lagrangePoints m shares)
  let g' := lagrangePoly (ZMod p) (lagrangePoints m' shares)
  -- The tail polynomial: q' such that g'(x) = m' + x * q'(x)
  -- We have g(x) = m + x * q(x), so:
  -- q' = q + (g' - g).divX
  q + (g' - g).divX

/-- Helper: (C a + X * q).divX = q -/
theorem divX_C_add_X_mul {R : Type*} [Semiring R] (a : R) (q : Polynomial R) :
    (C a + X * q).divX = q := by
  ext n
  simp only [coeff_divX, coeff_add, coeff_C, coeff_X_mul]
  simp

/-- Helper: X * r.divX = r - C (r.coeff 0) -/
theorem X_mul_divX_eq {R : Type*} [Ring R] (r : Polynomial R) :
    X * r.divX = r - C (r.coeff 0) := by
  have h := X_mul_divX_add r
  have : X * r.divX + C (r.coeff 0) - C (r.coeff 0) = X * r.divX := by
    simp only [add_sub_cancel_right]
  rw [← this, h]

/-- If `acc` evaluates to `1` at `xi`, then so does the fold of the Lagrange basis factors
for `xi` over `xs` started at `acc`. -/
lemma lagrangeBasis_eval_self_aux {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi : F) (acc : Polynomial F) (h_acc : acc.eval xi = 1) :
    (xs.foldl (fun a xj =>
      if xj = xi then a
      else a * (C (xi - xj)⁻¹ * (X - C xj))
    ) acc).eval xi = 1 := by
  induction xs generalizing acc with
  | nil => exact h_acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : x = xi
    · simp only [hx, ↓reduceIte]
      exact ih acc h_acc
    · simp only [hx, ↓reduceIte]
      apply ih
      rw [eval_mul, h_acc, one_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C]
      exact inv_mul_cancel₀ (sub_ne_zero_of_ne (Ne.symm hx))

/-- Lagrange basis evaluates to 1 at xi -/
theorem lagrangeBasis_eval_self {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi : F) (_h_nodup : xs.Nodup) (_h_mem : xi ∈ xs) :
    (lagrangeBasis F xs xi).eval xi = 1 := by
  unfold lagrangeBasis
  exact lagrangeBasis_eval_self_aux xs xi 1 eval_one

/-- If `acc` vanishes at `xj`, then so does the fold of the Lagrange basis factors over `xs`
started at `acc`. -/
lemma lagrangeBasis_eval_zero_aux {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi xj : F) (acc : Polynomial F) (h_acc : acc.eval xj = 0) :
    (xs.foldl (fun a xk =>
      if xk = xi then a
      else a * (C (xi - xk)⁻¹ * (X - C xk))
    ) acc).eval xj = 0 := by
  induction xs generalizing acc with
  | nil => exact h_acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : x = xi
    · simp only [hx, ↓reduceIte]
      exact ih acc h_acc
    · simp only [hx, ↓reduceIte]
      apply ih
      rw [eval_mul, h_acc, zero_mul]

/-- If `xj ≠ xi` occurs in `xs`, the fold of the Lagrange basis factors for `xi` over `xs`
vanishes at `xj`, since it contains the factor in `X - C xj`. -/
lemma lagrangeBasis_eval_other_aux {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi xj : F) (h_ne : xi ≠ xj) (h_mem : xj ∈ xs)
    (acc : Polynomial F) :
    (xs.foldl (fun a xk =>
      if xk = xi then a
      else a * (C (xi - xk)⁻¹ * (X - C xk))
    ) acc).eval xj = 0 := by
  induction xs generalizing acc with
  | nil => simp at h_mem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h_mem with (rfl | h_mem')
    · -- xj is the head of the list (x = xj)
      have hx : xj ≠ xi := h_ne.symm
      simp only [hx, ↓reduceIte]
      -- The factor (C (xi - xj)⁻¹ * (X - C xj)) evaluates to 0 at xj
      apply lagrangeBasis_eval_zero_aux
      rw [eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, sub_self, mul_zero, mul_zero]
    · -- xj is in the tail
      by_cases hx : x = xi
      · simp only [hx, ↓reduceIte]
        exact ih h_mem' acc
      · simp only [hx, ↓reduceIte]
        exact ih h_mem' (acc * (C (xi - x)⁻¹ * (X - C x)))

/-- Lagrange basis evaluates to 0 at other points -/
theorem lagrangeBasis_eval_other {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi xj : F) (h_ne : xi ≠ xj) (h_mem_j : xj ∈ xs) :
    (lagrangeBasis F xs xi).eval xj = 0 := by
  unfold lagrangeBasis
  exact lagrangeBasis_eval_other_aux xs xi xj h_ne h_mem_j 1

/-- Adding the weighted basis polynomials of points whose first coordinates differ from
`x ∈ xs` leaves the value of the accumulated polynomial at `x` unchanged. -/
lemma lagrangePoly_foldl_general {F : Type*} [Field F] [DecidableEq F]
    (points : List (F × F)) (xs : List F) (_h_nodup : xs.Nodup)
    (x : F) (h_x_mem : x ∈ xs) (acc : Polynomial F) (v : F)
    (h_acc : acc.eval x = v)
    (h_fst_ne : ∀ p ∈ points, p.1 ≠ x) :
    (points.foldl (fun a (xi, yi) => a + C yi * lagrangeBasis F xs xi) acc).eval x = v := by
  induction points generalizing acc with
  | nil => exact h_acc
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h_ne : p.1 ≠ x := h_fst_ne p List.mem_cons_self
    have h_acc' : (acc + C p.2 * lagrangeBasis F xs p.1).eval x = v := by
      rw [eval_add, eval_mul, eval_C, h_acc, lagrangeBasis_eval_other xs p.1 x h_ne h_x_mem, mul_zero, add_zero]
    exact ih (acc + C p.2 * lagrangeBasis F xs p.1) h_acc' (fun q hq => h_fst_ne q (List.mem_cons_of_mem p hq))

/-- Lagrange interpolation evaluates correctly at interpolation points -/
theorem lagrangePoly_eval {F : Type*} [Field F] [DecidableEq F]
    (points : List (F × F)) (h_nodup : (points.map Prod.fst).Nodup)
    (x y : F) (h_mem : (x, y) ∈ points) :
    (lagrangePoly F points).eval x = y := by
  unfold lagrangePoly
  obtain ⟨before, after, h_split⟩ := List.append_of_mem h_mem
  let xs := points.map Prod.fst
  have h_x_mem_xs : x ∈ xs := List.mem_map_of_mem h_mem
  -- Rewrite to split form and use foldl_append
  have h_eq : points.foldl (fun acc (xi, yi) => acc + C yi * lagrangeBasis F xs xi) 0 =
      after.foldl (fun a (xi, yi) => a + C yi * lagrangeBasis F xs xi)
        ((before.foldl (fun a (xi, yi) => a + C yi * lagrangeBasis F xs xi) 0) +
          C y * lagrangeBasis F xs x) := by
    simp only [h_split, List.foldl_append, List.foldl_cons]
  rw [h_eq]
  -- After folding over `before`, eval at x is 0
  have h_before_fst_ne : ∀ p ∈ before, p.1 ≠ x := by
    intro p hp heq
    have h_x_in_before : x ∈ before.map Prod.fst := by rw [← heq]; exact List.mem_map_of_mem hp
    have h_nodup' : (before.map Prod.fst ++ x :: after.map Prod.fst).Nodup := by
      rw [h_split] at h_nodup; simp only [List.map_append, List.map_cons] at h_nodup; exact h_nodup
    have h_disjoint := (List.nodup_append.mp h_nodup').2.2
    have h_x_in_rest : x ∈ x :: after.map Prod.fst := List.mem_cons_self
    exact h_disjoint x h_x_in_before x h_x_in_rest rfl
  have h_before_eval : (before.foldl (fun a (xi, yi) => a + C yi * lagrangeBasis F xs xi) 0).eval x = 0 :=
    lagrangePoly_foldl_general before xs h_nodup x h_x_mem_xs 0 0 eval_zero h_before_fst_ne
  -- After adding (x, y): eval is 0 + y * 1 = y
  have h_step_eval : ((before.foldl (fun a (xi, yi) => a + C yi * lagrangeBasis F xs xi) 0) +
      C y * lagrangeBasis F xs x).eval x = y := by
    rw [eval_add, eval_mul, eval_C, h_before_eval, zero_add,
        lagrangeBasis_eval_self xs x h_nodup h_x_mem_xs, mul_one]
  -- After folding over `after`, eval stays y
  have h_after_fst_ne : ∀ p ∈ after, p.1 ≠ x := by
    intro p hp heq
    have h_x_in_after : x ∈ after.map Prod.fst := by rw [← heq]; exact List.mem_map_of_mem hp
    have h_nodup' : (before.map Prod.fst ++ x :: after.map Prod.fst).Nodup := by
      rw [h_split] at h_nodup; simp only [List.map_append, List.map_cons] at h_nodup; exact h_nodup
    have h_nodup_mid_after := (List.nodup_append.mp h_nodup').2.1
    exact (List.nodup_cons.mp h_nodup_mid_after).1 h_x_in_after
  exact lagrangePoly_foldl_general after xs h_nodup x h_x_mem_xs _ y h_step_eval h_after_fst_ne

/-- Key identity: the bijected polynomial evaluates the same as the original at party points.

This is the core algebraic lemma for the security proof. The key insight is that
g and g' (the Lagrange interpolations) both pass through the same share points,
so they agree at party evaluation points. The difference g' - g is zero at those points,
which means the adjustment to q doesn't change the evaluations at party points.
-/
theorem polyBij_eval_eq {p n : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (parties : List (Party n)) (m m' : Word p) (q : Polynomial (ZMod p))
    (pt : Word p) (h_pt_in_shares : ∃ x : Party n, x ∈ parties ∧ partyToWord p n x = pt)
    (h_nodup : ((lagrangePoints m (makeShares p n m q parties)).map Prod.fst).Nodup) :
    (C m' + X * (polyBij p n parties m m' q)).eval pt =
    (C m + X * q).eval pt := by
  unfold polyBij
  simp only
  -- Let shares = makeShares m q parties
  let shares := makeShares p n m q parties
  let g  := lagrangePoly (ZMod p) (lagrangePoints m shares)
  let g' := lagrangePoly (ZMod p) (lagrangePoints m' shares)
  -- Get the party and the equality pt = partyToWord party
  obtain ⟨party, h_party_mem, h_pt_eq⟩ := h_pt_in_shares
  -- The share for party is (pt, (C m + X * q).eval pt)
  let y := (C m + X * q).eval pt
  -- Both g and g' interpolate through this point
  have h_y_eq : y = m + pt * q.eval pt := by
    simp only [y, eval_add, eval_mul, eval_C, eval_X]
  have h_pt_in_lagrangePoints : (pt, y) ∈ lagrangePoints m shares := by
    unfold lagrangePoints shares makeShares makeShare
    simp only [List.mem_cons, List.mem_map]
    right
    refine ⟨party, h_party_mem, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · exact h_pt_eq
    · rw [h_y_eq, ← h_pt_eq]; simp only [eval_add, eval_mul, eval_C, eval_X]
  have h_pt_in_lagrangePoints' : (pt, y) ∈ lagrangePoints m' shares := by
    unfold lagrangePoints shares makeShares makeShare
    simp only [List.mem_cons, List.mem_map]
    right
    refine ⟨party, h_party_mem, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · exact h_pt_eq
    · rw [h_y_eq, ← h_pt_eq]; simp only [eval_add, eval_mul, eval_C, eval_X]
  -- g(pt) = y and g'(pt) = y
  have h_nodup' : ((lagrangePoints m' shares).map Prod.fst).Nodup := by
    unfold lagrangePoints; simp only [List.map_cons]; exact h_nodup
  have h_g_eval : g.eval pt = y := lagrangePoly_eval (lagrangePoints m shares) h_nodup pt y h_pt_in_lagrangePoints
  have h_g'_eval : g'.eval pt = y := lagrangePoly_eval (lagrangePoints m' shares) h_nodup' pt y h_pt_in_lagrangePoints'
  -- Therefore (g' - g).eval pt = 0
  have h_diff_eval : (g' - g).eval pt = 0 := by
    rw [eval_sub, h_g_eval, h_g'_eval, sub_self]
  -- Now compute: (C m' + X * (q + (g' - g).divX)).eval pt
  -- = m' + pt * (q.eval pt + (g' - g).divX.eval pt)
  -- Use identity: X * r.divX = r - C (r.coeff 0)
  -- So pt * (g' - g).divX.eval pt = (g' - g).eval pt - (g' - g).coeff 0
  --                                = 0 - (g' - g).coeff 0
  have h_divX_identity : pt * (g' - g).divX.eval pt = (g' - g).eval pt - (g' - g).coeff 0 := by
    have h := X_mul_divX_eq (g' - g)
    calc pt * (g' - g).divX.eval pt
        = (X * (g' - g).divX).eval pt := by rw [eval_mul, eval_X]
      _ = ((g' - g) - C ((g' - g).coeff 0)).eval pt := by rw [h]
      _ = (g' - g).eval pt - (g' - g).coeff 0 := by rw [eval_sub, eval_C]
  rw [h_diff_eval] at h_divX_identity
  simp only [zero_sub] at h_divX_identity
  -- The coeff 0 of g' - g = g'.coeff 0 - g.coeff 0 = m' - m
  -- (since g(0) = m and g'(0) = m')
  have h_coeff_diff : (g' - g).coeff 0 = m' - m := by
    simp only [coeff_sub]
    -- g.coeff 0 = m (constant term of Lagrange poly passing through (0, m))
    -- g'.coeff 0 = m' (constant term of Lagrange poly passing through (0, m'))
    -- This requires showing that lagrangePoly evaluated at 0 gives the y-value at x=0
    have h_0_in_g : (0, m) ∈ lagrangePoints m shares := by unfold lagrangePoints; exact List.mem_cons_self
    have h_0_in_g' : (0, m') ∈ lagrangePoints m' shares := by unfold lagrangePoints; exact List.mem_cons_self
    have h_g_0 : g.eval 0 = m := lagrangePoly_eval _ h_nodup 0 m h_0_in_g
    have h_g'_0 : g'.eval 0 = m' := lagrangePoly_eval _ h_nodup' 0 m' h_0_in_g'
    -- eval 0 = coeff 0 for any polynomial? No, that's only for constant polys
    -- Actually eval 0 p = p.coeff 0 + 0 * (stuff) = sum of c_i * 0^i = c_0
    have h_eval_zero_eq_coeff : ∀ r : Polynomial (ZMod p), r.eval 0 = r.coeff 0 := by
      intro r
      exact (coeff_zero_eq_eval_zero r).symm
    rw [← h_eval_zero_eq_coeff g, ← h_eval_zero_eq_coeff g', h_g_0, h_g'_0]
  -- So pt * (g' - g).divX.eval pt = -(m' - m) = m - m'
  rw [h_coeff_diff] at h_divX_identity
  -- Now the main calculation
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring_nf
  rw [h_divX_identity]
  ring

/-- The bijection preserves shares: shares for (m', polyBij ...) = shares for (m, q). -/
theorem sec_poly_bij {p n : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (parties : List (Party n)) (m m' : Word p) (q : Polynomial (ZMod p))
    (huniq : parties.Nodup) :
    makeShares p n m' (polyBij p n parties m m' q) parties =
    makeShares p n m q parties := by
  -- Unfold makeShares
  unfold makeShares

  -- The goal is to show:
  -- parties.map (makeShare (C m' + X * polyBij...)) = parties.map (makeShare (C m + X * q))

  -- It suffices to show that the polynomials evaluate to the same values at party points
  apply List.map_congr_left
  intro x hx

  -- Unfold makeShare
  unfold makeShare
  simp only

  -- The goal is now to show that the evaluations are equal at partyToWord x
  congr 1

  -- Apply the key identity
  have h_pt_in : ∃ y : Party n, y ∈ parties ∧ partyToWord p n y = partyToWord p n x := ⟨x, hx, rfl⟩
  -- Need to prove nodup for lagrangePoints
  -- This requires n < p (so partyToWord is nonzero and injective) and parties.Nodup
  have h_nodup_lagrange : ((lagrangePoints m (makeShares p n m q parties)).map Prod.fst).Nodup := by
    unfold lagrangePoints makeShares makeShare
    simp only [List.map_cons, List.map_map]
    apply List.Nodup.cons
    · -- 0 ∉ partyToWord image (since partyToWord x = x.val + 1 ≠ 0 when n < p)
      simp only [List.mem_map, Function.comp_apply, not_exists, not_and]
      intro party' _
      exact partyToWord_ne_zero hn_lt_p party'
    · -- partyToWord is injective on parties (since huniq and partyToWord is injective)
      have h_inj : Function.Injective (partyToWord p n) := partyToWord_injective hn_lt_p
      convert huniq.map h_inj using 1
      simp [Function.comp]
  exact polyBij_eval_eq parties m m' q (partyToWord p n x) h_pt_in h_nodup_lagrange

/-- Helper: involution algebra -/
theorem divX_sub_neg {R : Type*} [Ring R] (g g' : Polynomial R) :
    (g - g').divX = -(g' - g).divX := by
  ext n
  simp only [coeff_divX, coeff_neg, coeff_sub, neg_sub]

/-- The bijection is involutive: applying it twice returns the original. -/
theorem bij_poly_bij {p n : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (parties : List (Party n)) (m m' : Word p) (q : Polynomial (ZMod p))
    (huniq : parties.Nodup) :
    polyBij p n parties m' m (polyBij p n parties m m' q) = q := by
  -- The key insight is that by sec_poly_bij, the shares are preserved,
  -- so the Lagrange interpolations are the same, and the bijection cancels out.

  -- Use the fact that makeShares m' (polyBij...) = makeShares m q
  have h_shares : makeShares p n m' (polyBij p n parties m m' q) parties =
                  makeShares p n m q parties := sec_poly_bij hn_lt_p parties m m' q huniq

  -- Define the shares for clarity
  let shares := makeShares p n m q parties
  let g  := lagrangePoly (ZMod p) (lagrangePoints m shares)
  let g' := lagrangePoly (ZMod p) (lagrangePoints m' shares)

  -- Key observations:
  -- 1. polyBij m m' q = q + (g' - g).divX  (by definition)
  -- 2. makeShares m' (polyBij m m' q) = shares  (by h_shares)
  -- 3. Therefore, when we apply polyBij m' m to (polyBij m m' q):
  --    - The shares computed are shares (not some new shares)
  --    - The Lagrange interpolations are g' (for m') and g (for m)
  --    - So polyBij m' m (polyBij m m' q) = (polyBij m m' q) + (g - g').divX
  --                                       = q + (g' - g).divX + (g - g').divX
  --                                       = q

  -- Prove the result by showing the algebra works out
  have h1 : polyBij p n parties m m' q = q + (g' - g).divX := rfl

  -- The key step: when polyBij m' m is applied, it uses the same shares
  -- So the Lagrange polynomials are g' and g (swapped roles)
  have h2 : polyBij p n parties m' m (polyBij p n parties m m' q) =
            (polyBij p n parties m m' q) +
            (lagrangePoly (ZMod p) (lagrangePoints m (makeShares p n m' (polyBij p n parties m m' q) parties)) -
             lagrangePoly (ZMod p) (lagrangePoints m' (makeShares p n m' (polyBij p n parties m m' q) parties))).divX := rfl

  -- Substitute h_shares into h2
  rw [h_shares] at h2
  -- Now h2 says polyBij m' m (polyBij m m' q) = (polyBij m m' q) + (g - g').divX
  rw [h2, h1]

  -- Goal: q + (g' - g).divX + (g - g').divX = q
  have h_cancel : (g' - g).divX + (g - g').divX = 0 := by
    rw [divX_sub_neg g g']
    simp
  calc q + (g' - g).divX + (g - g').divX
      = q + ((g' - g).divX + (g - g').divX) := by ring
    _ = q + 0 := by rw [h_cancel]
    _ = q := by ring

/-- The bijection on polynomial encodings (for finite types). -/
noncomputable def shareBij (p n t' : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (parties : List (Party n)) (m m' : Word p)
    (c : PolyEnc p t') : PolyEnc p t' :=
  let q := natToPoly p t' c.val
  let q' := polyBij p n parties m m' q
  Fin.mk (polyToNat p t' q' % numPolys p t') (Nat.mod_lt _ (by
    unfold numPolys
    exact Nat.pow_pos (Nat.Prime.pos (Fact.out (p := Nat.Prime p)))))

/-- The underlying natural number of `shareBij p n t' parties m m' c` is the encoding of the
polynomial obtained by decoding `c` and transporting it along `polyBij`, taken modulo
`numPolys p t'`. -/
theorem shareBij_val (p n t' : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (parties : List (Party n)) (m m' : Word p) (c : PolyEnc p t') :
    (shareBij p n t' parties m m' c : Nat)
      = polyToNat p t' (polyBij p n parties m m' (natToPoly p t' (c : Nat)))
          % numPolys p t' := rfl

/-- Degree bound for lagrangeBasis foldl helper (simple version) -/
theorem lagrangeBasis_natDegree_foldl_le {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi : F) (acc : Polynomial F) (n : Nat) (h_acc : acc.natDegree ≤ n) :
    (xs.foldl (fun a xj =>
      if xj = xi then a
      else a * (C (xi - xj)⁻¹ * (X - C xj))
    ) acc).natDegree ≤ n + xs.length := by
  induction xs generalizing acc n with
  | nil => simp only [List.foldl_nil, List.length_nil]; omega
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases hx : x = xi
    · -- Skip this element (xi = x)
      simp only [hx, ↓reduceIte]
      have h := ih acc n h_acc
      omega
    · simp only [hx, ↓reduceIte]
      have h_mul_deg : (acc * (C (xi - x)⁻¹ * (X - C x))).natDegree ≤ n + 1 := by
        calc (acc * (C (xi - x)⁻¹ * (X - C x))).natDegree
            ≤ acc.natDegree + (C (xi - x)⁻¹ * (X - C x)).natDegree := natDegree_mul_le
          _ ≤ n + (C (xi - x)⁻¹ * (X - C x)).natDegree := by omega
          _ ≤ n + 1 := by
              have hdeg : (C (xi - x)⁻¹ * (X - C x)).natDegree ≤ 1 := by
                calc (C (xi - x)⁻¹ * (X - C x)).natDegree
                    ≤ (C (xi - x)⁻¹).natDegree + (X - C x).natDegree := natDegree_mul_le
                  _ = 0 + (X - C x).natDegree := by simp
                  _ ≤ 0 + 1 := by simp only [natDegree_X_sub_C, zero_add, le_refl]
              omega
      have h := ih (acc * (C (xi - x)⁻¹ * (X - C x))) (n + 1) h_mul_deg
      omega

/-- Degree bound for lagrangeBasis (general) -/
theorem lagrangeBasis_natDegree_le {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi : F) :
    (lagrangeBasis F xs xi).natDegree ≤ xs.length := by
  unfold lagrangeBasis
  have h := lagrangeBasis_natDegree_foldl_le xs xi 1 0 (by simp)
  omega

/-- Foldl helper with skip tracking -/
theorem lagrangeBasis_natDegree_foldl_skip {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi : F) (acc : Polynomial F) (n : Nat) (h_acc : acc.natDegree ≤ n)
    (h_mem : xi ∈ xs) :
    (xs.foldl (fun a xj =>
      if xj = xi then a
      else a * (C (xi - xj)⁻¹ * (X - C xj))
    ) acc).natDegree ≤ n + xs.length - 1 := by
  induction xs generalizing acc n with
  | nil => simp at h_mem
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rcases List.mem_cons.mp h_mem with (hx | hx_in_xs)
    · -- x = xi, so we skip this element
      subst hx
      simp only [↓reduceIte]
      have h := lagrangeBasis_natDegree_foldl_le xs xi acc n h_acc
      omega
    · -- xi ∈ xs, so we recurse with tighter bound
      by_cases hx : x = xi
      · -- x = xi (contradicts hx_in_xs? No, xi could appear twice)
        simp only [hx, ↓reduceIte]
        have h := ih acc n h_acc hx_in_xs
        omega
      · simp only [hx, ↓reduceIte]
        have h_mul_deg : (acc * (C (xi - x)⁻¹ * (X - C x))).natDegree ≤ n + 1 := by
          calc (acc * (C (xi - x)⁻¹ * (X - C x))).natDegree
              ≤ acc.natDegree + (C (xi - x)⁻¹ * (X - C x)).natDegree := natDegree_mul_le
            _ ≤ n + (C (xi - x)⁻¹ * (X - C x)).natDegree := by omega
            _ ≤ n + 1 := by
                have hdeg : (C (xi - x)⁻¹ * (X - C x)).natDegree ≤ 1 := by
                  calc (C (xi - x)⁻¹ * (X - C x)).natDegree
                      ≤ (C (xi - x)⁻¹).natDegree + (X - C x).natDegree := natDegree_mul_le
                    _ = 0 + (X - C x).natDegree := by simp
                    _ ≤ 0 + 1 := by simp only [natDegree_X_sub_C, zero_add, le_refl]
                omega
        have h := ih (acc * (C (xi - x)⁻¹ * (X - C x))) (n + 1) h_mul_deg hx_in_xs
        omega

/-- Degree bound for lagrangeBasis when xi is in the list -/
theorem lagrangeBasis_natDegree_lt {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) (xi : F) (h_mem : xi ∈ xs) :
    (lagrangeBasis F xs xi).natDegree ≤ xs.length - 1 := by
  unfold lagrangeBasis
  have h := lagrangeBasis_natDegree_foldl_skip xs xi 1 0 (by simp) h_mem
  omega

/-- Degree bound for lagrangePoly foldl helper using tighter bound -/
theorem lagrangePoly_natDegree_foldl_le {F : Type*} [Field F] [DecidableEq F]
    (points : List (F × F)) (xs : List F) (acc : Polynomial F)
    (h_acc : acc.natDegree ≤ xs.length - 1)
    (h_points_subset : ∀ p ∈ points, p.1 ∈ xs) :
    (points.foldl (fun a (xi, yi) => a + C yi * lagrangeBasis F xs xi) acc).natDegree ≤
      xs.length - 1 := by
  induction points generalizing acc with
  | nil =>
    simp only [List.foldl_nil]
    exact h_acc
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp_mem : p.1 ∈ xs := h_points_subset p (List.mem_cons.mpr (Or.inl rfl))
    have h_term : (C p.2 * lagrangeBasis F xs p.1).natDegree ≤ xs.length - 1 := by
      calc (C p.2 * lagrangeBasis F xs p.1).natDegree
          ≤ (C p.2).natDegree + (lagrangeBasis F xs p.1).natDegree := natDegree_mul_le
        _ = 0 + (lagrangeBasis F xs p.1).natDegree := by simp
        _ ≤ xs.length - 1 := by linarith [lagrangeBasis_natDegree_lt xs p.1 hp_mem]
    have h_bound : (acc + C p.2 * lagrangeBasis F xs p.1).natDegree ≤ xs.length - 1 := by
      calc (acc + C p.2 * lagrangeBasis F xs p.1).natDegree
          ≤ max acc.natDegree (C p.2 * lagrangeBasis F xs p.1).natDegree := natDegree_add_le _ _
        _ ≤ max (xs.length - 1) (xs.length - 1) := max_le_max h_acc h_term
        _ = xs.length - 1 := max_self _
    exact ih (acc + C p.2 * lagrangeBasis F xs p.1) h_bound
        (fun q hq => h_points_subset q (List.mem_cons_of_mem p hq))

/-- Degree bound for lagrangePoly: polynomial through k points has degree ≤ k - 1 -/
theorem lagrangePoly_natDegree_le {F : Type*} [Field F] [DecidableEq F]
    (points : List (F × F)) :
    (lagrangePoly F points).natDegree ≤ points.length - 1 := by
  unfold lagrangePoly
  have hxs_len : (points.map Prod.fst).length = points.length := by simp
  by_cases hpts : points.length = 0
  · cases points with
    | nil => simp
    | cons _ _ => simp at hpts
  · have h_subset : ∀ p ∈ points, p.1 ∈ points.map Prod.fst := fun p hp => by
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have h := lagrangePoly_natDegree_foldl_le points (points.map Prod.fst) 0
        (by simp) h_subset
    simp only [hxs_len] at h
    exact h

/-- Bound on degree of polyBij output -/
theorem polyBij_degree_bound {p n : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (parties : List (Party n)) (m m' : Word p) (q : Polynomial (ZMod p))
    (hq : q.natDegree < parties.length) :
    (polyBij p n parties m m' q).natDegree < parties.length + 1 := by
  -- polyBij q = q + (g' - g).divX where g, g' are Lagrange interpolations
  -- through |parties| + 1 points
  simp only [polyBij]
  let shares := makeShares p n m q parties
  let g := lagrangePoly (ZMod p) (lagrangePoints m shares)
  let g' := lagrangePoly (ZMod p) (lagrangePoints m' shares)
  -- shares has length = |parties|
  have h_shares_len : shares.length = parties.length := by
    unfold shares makeShares
    simp only [List.length_map]
  -- lagrangePoints has length = 1 + |parties|
  have h_lagrange_len : (lagrangePoints m shares).length = parties.length + 1 := by
    unfold lagrangePoints
    simp only [List.length_cons, h_shares_len]
  -- Degree bound for g and g'
  have hg_deg : g.natDegree ≤ parties.length := by
    have h := lagrangePoly_natDegree_le (lagrangePoints m shares)
    rw [h_lagrange_len] at h
    simp only [Nat.add_sub_cancel] at h
    exact h
  have hg'_deg : g'.natDegree ≤ parties.length := by
    have h := lagrangePoly_natDegree_le (lagrangePoints m' shares)
    -- Same length for m' since shares is the same
    have h_len' : (lagrangePoints m' shares).length = parties.length + 1 := by
      unfold lagrangePoints
      simp only [List.length_cons, h_shares_len]
    rw [h_len'] at h
    simp only [Nat.add_sub_cancel] at h
    exact h
  -- Degree bound for g' - g
  have h_sub_deg : (g' - g).natDegree ≤ parties.length := by
    calc (g' - g).natDegree
        ≤ max g'.natDegree g.natDegree := natDegree_sub_le _ _
      _ ≤ max parties.length parties.length := max_le_max hg'_deg hg_deg
      _ = parties.length := max_self _
  -- Degree bound for (g' - g).divX
  have h_divX_deg : (g' - g).divX.natDegree ≤ parties.length := by
    calc (g' - g).divX.natDegree
        ≤ (g' - g).natDegree := natDegree_divX_le
      _ ≤ parties.length := h_sub_deg
  -- Final degree bound
  calc (q + (g' - g).divX).natDegree
      ≤ max q.natDegree (g' - g).divX.natDegree := natDegree_add_le _ _
    _ ≤ max (parties.length - 1) parties.length := by
        apply max_le_max
        · omega
        · exact h_divX_deg
    _ = parties.length := max_eq_right (Nat.sub_le _ _)
    _ < parties.length + 1 := Nat.lt_succ_self _

/-- `natToPoly` has bounded degree.
    Exposed (was private) so the VSS infrastructure in
    `MPC/MulGateActive.lean` can use it to discharge the degree
    bound in the refactored `VSSTranscript` structure. -/
theorem natToPoly_natDegree_lt {p : Nat} [hp : Fact (Nat.Prime p)] (t a : Nat) (ht : t > 0) :
    (natToPoly p t a).natDegree < t := by
  have h := natToPoly_degree_lt (p := p) t a
  rcases h with h | hz
  · omega
  · omega

/-- Helper: polyBij degree bound when parties.length ≤ t' -/
theorem polyBij_degree_for_encoding {p n t' : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (parties : List (Party n)) (m m' : Word p) (q : Polynomial (ZMod p))
    (hsize : parties.length ≤ t') (ht' : t' > 0)
    (hq : q.natDegree < t') :
    (polyBij p n parties m m' q).natDegree < t' := by
  -- polyBij q = q + (g' - g).divX
  -- Key bounds:
  -- - g, g' have degree ≤ parties.length (Lagrange through parties.length + 1 points)
  -- - (g' - g).divX has degree ≤ parties.length - 1 (divX reduces degree by 1)
  -- - When parties.length ≤ t', this gives degree ≤ t' - 1 < t'
  unfold polyBij
  let shares := makeShares p n m q parties
  let g := lagrangePoly (ZMod p) (lagrangePoints m shares)
  let g' := lagrangePoly (ZMod p) (lagrangePoints m' shares)

  -- shares has length = |parties|
  have h_shares_len : shares.length = parties.length := by
    unfold shares makeShares
    simp only [List.length_map]

  -- lagrangePoints has length = 1 + |parties|
  have h_lagrange_len : (lagrangePoints m shares).length = parties.length + 1 := by
    unfold lagrangePoints
    simp only [List.length_cons, h_shares_len]

  -- Degree bound for g and g'
  have hg_deg : g.natDegree ≤ parties.length := by
    have h := lagrangePoly_natDegree_le (lagrangePoints m shares)
    rw [h_lagrange_len] at h
    simp only [Nat.add_sub_cancel] at h
    exact h

  have hg'_deg : g'.natDegree ≤ parties.length := by
    have h := lagrangePoly_natDegree_le (lagrangePoints m' shares)
    have h_len' : (lagrangePoints m' shares).length = parties.length + 1 := by
      unfold lagrangePoints
      simp only [List.length_cons, h_shares_len]
    rw [h_len'] at h
    simp only [Nat.add_sub_cancel] at h
    exact h

  -- Degree bound for g' - g
  have h_sub_deg : (g' - g).natDegree ≤ parties.length := by
    calc (g' - g).natDegree
        ≤ max g'.natDegree g.natDegree := natDegree_sub_le _ _
      _ ≤ max parties.length parties.length := max_le_max hg'_deg hg_deg
      _ = parties.length := max_self _

  -- Key: divX reduces degree by 1
  have h_divX_deg : (g' - g).divX.natDegree ≤ parties.length - 1 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right h_sub_deg 1

  -- Final degree bound
  calc (q + (g' - g).divX).natDegree
      ≤ max q.natDegree (g' - g).divX.natDegree := natDegree_add_le _ _
    _ ≤ max (t' - 1) (parties.length - 1) := by
        apply max_le_max
        · omega
        · exact h_divX_deg
    _ ≤ t' - 1 := max_le (le_refl _) (by omega)
    _ < t' := by omega

/-- Helper: shareBij m' m is a left inverse of shareBij m m' -/
theorem shareBij_left_inverse {p n t' : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (parties : List (Party n)) (m m' : Word p)
    (huniq : parties.Nodup) (hsize : parties.length ≤ t')
    (c : PolyEnc p t') :
    shareBij p n t' parties m' m (shareBij p n t' parties m m' c) = c := by
  -- Reduce to an equation between the underlying natural numbers, and expose both layers
  -- of `shareBij` through `shareBij_val`.
  apply Fin.val_injective
  rw [shareBij_val, shareBij_val]

  -- Key polynomials
  let q := natToPoly p t' c.val
  let q' := polyBij p n parties m m' q

  -- Handle the t' = 0 case separately
  by_cases ht' : t' = 0
  · -- When t' = 0, PolyEnc p 0 = Fin 1, so there's only one element
    subst ht'
    simp only [numPolys, Nat.pow_zero, Nat.mod_one]
    -- c.val = 0 since c : Fin 1
    exact (Nat.lt_one_iff.mp c.isLt).symm

  -- Now t' > 0
  have ht'_pos : t' > 0 := Nat.pos_of_ne_zero ht'

  -- Step 1: Degree bound for q
  have hq_deg : q.natDegree < t' := natToPoly_natDegree_lt t' c.val ht'_pos

  -- Step 2: Degree bound for q'
  have hq'_deg : q'.natDegree < t' := polyBij_degree_for_encoding parties m m' q hsize ht'_pos hq_deg

  -- Step 3: polyToNat q' < numPolys, so mod is identity
  have hq'_bound : polyToNat p t' q' < numPolys p t' := by
    unfold numPolys
    exact polyToNat_bound t' q'

  have hmod_q' : polyToNat p t' q' % numPolys p t' = polyToNat p t' q' := Nat.mod_eq_of_lt hq'_bound

  -- Step 4: poly_nat_poly gives natToPoly (polyToNat q') = q'
  have h_roundtrip_q' : natToPoly p t' (polyToNat p t' q') = q' := poly_nat_poly t' q' hq'_deg

  -- Step 5: bij_poly_bij gives polyBij m' m q' = q
  have h_bij : polyBij p n parties m' m q' = q := bij_poly_bij hn_lt_p parties m m' q huniq

  -- Step 6: Degree bound for the final application
  have h_final_deg : (polyBij p n parties m' m (natToPoly p t' (polyToNat p t' q' % numPolys p t'))).natDegree < t' := by
    rw [hmod_q', h_roundtrip_q', h_bij]
    exact hq_deg

  -- Step 7: The final polyToNat gives c.val
  have h_nat_roundtrip : polyToNat p t' q = c.val := by
    have h := nat_poly_nat (p := p) t' c.val (c.isLt)
    simp only [q] at h ⊢
    exact h

  -- Step 8: Final mod is identity since c.val < numPolys
  have hc_bound : c.val < numPolys p t' := c.isLt
  have hmod_c : c.val % numPolys p t' = c.val := Nat.mod_eq_of_lt hc_bound

  -- Combine everything
  rw [hmod_q', h_roundtrip_q', h_bij, h_nat_roundtrip, hmod_c]

/-- The shareBij is a bijection when parties list has size <= t'. -/
theorem bij_shareBij {p n t' : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (parties : List (Party n)) (m m' : Word p)
    (huniq : parties.Nodup) (hsize : parties.length ≤ t') :
    Function.Bijective (shareBij p n t' parties m m') := by
  -- The strategy is to show that shareBij m' m is the inverse of shareBij m m'
  -- This follows from bij_poly_bij: polyBij m' m (polyBij m m' q) = q

  -- For a function from a finite type to itself, we can show bijectivity
  -- by showing it's injective (since injective implies surjective for finite types)

  -- Injectivity: shareBij m' m is a left inverse, so shareBij m m' is injective
  have h_inj : Function.Injective (shareBij p n t' parties m m') := by
    intro c₁ c₂ h_eq
    -- Apply shareBij m' m to both sides
    have h1 := shareBij_left_inverse hn_lt_p parties m m' huniq hsize c₁
    have h2 := shareBij_left_inverse hn_lt_p parties m m' huniq hsize c₂
    -- shareBij m' m (shareBij m m' c₁) = c₁
    -- shareBij m' m (shareBij m m' c₂) = c₂
    -- h_eq : shareBij m m' c₁ = shareBij m m' c₂
    -- So c₁ = shareBij m' m (shareBij m m' c₁) = shareBij m' m (shareBij m m' c₂) = c₂
    rw [← h1, ← h2, h_eq]

  -- Surjectivity: for finite types, injectivity implies surjectivity
  have h_surj : Function.Surjective (shareBij p n t' parties m m') :=
    Finite.surjective_of_injective h_inj

  exact ⟨h_inj, h_surj⟩

/-! ## Security Games

We define two games:
- SHARE_tt: Generate shares for secret mL
- SHARE_ff: Generate shares for secret mR

The security theorem shows these games are perfectly indistinguishable
when the adversary requests at most t-1 shares.
-/

/-- Procedure identifier for the shares operation -/
def sharesProc : Nat := 0

/-- SHARE game: given (mL, mR, U), return shares of mL (if true) or mR (if false)
    for the parties in U. Returns empty list if |U| >= t. -/
noncomputable def SHARE (p n t' : Nat) [Fact (Nat.Prime p)] [NeZero n] (b : Bool)
    (mL mR : Word p) (parties : List (Party n)) : SPComp (List (Share p)) := do
  -- Check threshold: if too many parties requested, return empty
  if parties.length ≥ threshold t' then
    SPComp.pure []
  else
    -- Sample a random polynomial (encoded as Fin (p^t'))
    let enc ← SPComp.sample (PolyEnc p t')
    let q := natToPoly p t' enc.val
    let secret := if b then mL else mR
    let shares := makeShares p n secret q parties
    SPComp.pure shares

/-- Real game: shares of mL -/
noncomputable def SHARE_real (p n t' : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (mL mR : Word p) (parties : List (Party n)) : SPComp (List (Share p)) :=
  SHARE p n t' true mL mR parties

/-- Ideal game: shares of mR -/
noncomputable def SHARE_ideal (p n t' : Nat) [Fact (Nat.Prime p)] [NeZero n]
    (mL mR : Word p) (parties : List (Party n)) : SPComp (List (Share p)) :=
  SHARE p n t' false mL mR parties

/-! ## Security Proof -/

/-- The security games are perfectly indistinguishable when |parties| < t.

    The proof uses bijection coupling:
    1. When |parties| >= t, both games return []
    2. When |parties| < t, we use the polynomial bijection shareBij
       to couple the random polynomials such that the outputs match -/
theorem SHARE_equiv {p n t' : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (mL mR : Word p) (parties : List (Party n)) (huniq : parties.Nodup) :
    rHoare eqPre
      (SHARE_real p n t' mL mR parties)
      (SHARE_ideal p n t' mL mR parties)
      eqPost := by
  intro h₁ h₂ hheq
  simp only [eqPre] at hheq
  subst hheq
  unfold SHARE_real SHARE_ideal SHARE
  -- Case split on whether |parties| >= t
  by_cases hsize : parties.length ≥ threshold t'
  · -- Case: too many parties, both return []
    simp only [hsize, ↓reduceIte]
    simp only [SPComp.pure_def]
    apply liftR_pure
    simp_all
  · -- Case: |parties| < t, use bijection coupling
    push Not at hsize
    simp only [show ¬(parties.length ≥ threshold t') by omega, ↓reduceIte]
    simp only [SPComp.monad_bind_eq]
    have hsize' : parties.length ≤ t' := Nat.lt_add_one_iff.mp hsize

    -- Construct the bijection: shareBij mL mR maps enc (for mL) to enc' (for mR)
    -- Key insight: sec_poly_bij says makeShares m' (polyBij m m' q) = makeShares m q
    -- With m = mL, m' = mR: makeShares mR (polyBij mL mR q) = makeShares mL q
    -- So shareBij mL mR gives the correct coupling direction
    have bij_prop := bij_shareBij hn_lt_p parties mL mR huniq hsize'

    -- Convert Function.Bijective to Equiv
    let bij : PolyEnc p t' ≃ PolyEnc p t' := Equiv.ofBijective _ bij_prop

    -- The goal is to show:
    -- (sample PolyEnc).bind (shares mL) h₁  ⟨eqPost⟩#  (sample PolyEnc).bind (shares mR) h₁
    rw [SPComp.sample_bind_pure, SPComp.sample_bind_pure]

    -- Use bijection coupling: couple enc with bij enc
    -- We have: bij enc = shareBij mL mR enc
    -- By sec_poly_bij: makeShares mR (polyBij mL mR q) = makeShares mL q
    -- So: makeShares mR (natToPoly (shareBij mL mR enc)) = makeShares mL (natToPoly enc)
    have hCoupling := liftR_uniform_bij bij
    apply liftR_bind hCoupling
    intro enc enc' henc_rel
    -- henc_rel : bij enc = enc', i.e., shareBij mL mR enc = enc'
    apply liftR_pure
    simp only [eqPost]
    constructor
    · -- Show makeShares mL (natToPoly enc) = makeShares mR (natToPoly enc')
      simp only [Bool.false_eq_true, ↓reduceIte]

      -- First establish key facts about the polynomials
      let q := natToPoly p t' enc.val
      let q' := polyBij p n parties mL mR q

      -- Handle t' = 0 case
      by_cases ht' : t' = 0
      · simp_all [makeShares]

      -- Now t' > 0
      have ht'_pos : t' > 0 := Nat.pos_of_ne_zero ht'

      -- Degree bound for q
      have hq_deg : q.natDegree < t' := natToPoly_natDegree_lt t' enc.val ht'_pos

      -- Degree bound for q'
      have hq'_deg : q'.natDegree < t' := polyBij_degree_for_encoding parties mL mR q hsize' ht'_pos hq_deg

      -- polyToNat q' < numPolys, so mod is identity
      have hq'_bound : polyToNat p t' q' < numPolys p t' := polyToNat_bound t' q'
      have hmod_q' : polyToNat p t' q' % numPolys p t' = polyToNat p t' q' := Nat.mod_eq_of_lt hq'_bound

      -- Encoding roundtrip: natToPoly (polyToNat q') = q'
      have h_roundtrip : natToPoly p t' (polyToNat p t' q') = q' := poly_nat_poly t' q' hq'_deg

      -- The key step: show enc'.val = polyToNat q'
      -- From henc_rel: bij enc = enc', so shareBij mL mR enc = enc'
      have henc'_eq : enc' = shareBij p n t' parties mL mR enc := henc_rel.symm
      have henc'_val : enc'.val = polyToNat p t' q' % numPolys p t' := by
        rw [henc'_eq]
        rfl

      -- Therefore natToPoly enc'.val = q'
      have h_natToPoly_enc' : natToPoly p t' enc'.val = q' := by
        simp_all

      -- Now use sec_poly_bij with m = mL, m' = mR:
      -- makeShares mR (polyBij mL mR q) = makeShares mL q
      have h_sec := sec_poly_bij hn_lt_p parties mL mR q huniq

      -- h_sec : makeShares mR (polyBij mL mR q) = makeShares mL q
      -- i.e., makeShares mR q' = makeShares mL q

      -- Goal: makeShares mL (natToPoly enc) = makeShares mR (natToPoly enc')
      -- By h_sec.symm: makeShares mL q = makeShares mR q'
      -- And natToPoly enc = q, natToPoly enc' = q'
      -- So: makeShares mL (natToPoly enc) = makeShares mR (natToPoly enc')

      grind

    · simp_all

/-- Main theorem: Shamir secret sharing achieves perfect secrecy.

    For any set of parties U with |U| < t, and any adversary A,
    the advantage in distinguishing shares of mL from shares of mR is 0. -/
theorem unconditional_secrecy {p n t' : Nat} [hp : Fact (Nat.Prime p)] [hn : NeZero n]
    (hn_lt_p : n < p) (mL mR : Word p) (parties : List (Party n)) (huniq : parties.Nodup)
    (A : List (Share p) → SPComp Bool) :
    AdvantageA (SHARE_real p n t' mL mR parties)
               (SHARE_ideal p n t' mL mR parties) A = 0 := by
  apply advantage_zero_of_rHoare
  exact SHARE_equiv hn_lt_p mL mR parties huniq

/-! ## Reconstruction (Correctness)

For completeness, we also define share reconstruction.
This isn't needed for the security proof, but demonstrates
that the scheme is correct.
-/

/-- Reconstruct the secret from t or more shares using Lagrange interpolation.
    Returns the polynomial evaluated at 0. -/
noncomputable def reconstruct (F : Type*) [Field F] [DecidableEq F]
    (shares : List (F × F)) : F :=
  (lagrangePoly F shares).eval 0

/-- Correctness: reconstruction from t shares recovers the secret.
    Note: This requires that the x-coordinates are distinct, nonzero, and we have enough points.

    The polynomial f = C secret + X * q has degree ≤ q.natDegree + 1.
    With q.natDegree + 2 points, Lagrange interpolation uniquely determines f,
    so (lagrangePoly shares).eval 0 = f.eval 0 = secret.
-/
theorem reconstruct_correct (F : Type*) [Field F] [DecidableEq F] [IsDomain F]
    (secret : F) (q : Polynomial F) (xs : List F)
    (hxs_distinct : xs.Nodup) (hxs_nonzero : ∀ x ∈ xs, x ≠ 0)
    (hxs_len : xs.length = q.natDegree + 2) :
    let f := C secret + X * q
    let shares := xs.map fun x => (x, f.eval x)
    reconstruct F shares = secret := by
  intro f shares
  unfold reconstruct

  -- Let g be the Lagrange interpolation polynomial
  let g := lagrangePoly F shares

  -- Step 1: Establish that shares map Prod.fst to xs
  have h_shares_fst : shares.map Prod.fst = xs := by
    simp only [shares]
    rw [List.map_map]
    simp only [Function.comp_def, List.map_id']

  have h_shares_len : shares.length = xs.length := by simp [shares]

  -- Step 2: The Lagrange polynomial agrees with f on xs
  have h_nodup : (shares.map Prod.fst).Nodup := by
    rw [h_shares_fst]; exact hxs_distinct

  have h_g_agrees_f : ∀ x ∈ xs, g.eval x = f.eval x := by
    intro x hx
    have h_mem : (x, f.eval x) ∈ shares := by
      simp only [shares, List.mem_map]
      exact ⟨x, hx, rfl⟩
    exact lagrangePoly_eval shares h_nodup x (f.eval x) h_mem

  -- Step 3: Degree bounds
  have h_f_deg : f.natDegree ≤ q.natDegree + 1 := by
    calc f.natDegree
        ≤ max (C secret).natDegree (X * q).natDegree := natDegree_add_le _ _
      _ = max 0 (X * q).natDegree := by simp [natDegree_C]
      _ ≤ max 0 (1 + q.natDegree) := by
          by_cases hq : q = 0
          · simp [hq]
          · simp only [natDegree_X_mul hq]
            omega
      _ = q.natDegree + 1 := by omega

  have h_g_deg : g.natDegree ≤ q.natDegree + 1 := by
    have h := lagrangePoly_natDegree_le shares
    rw [h_shares_len, hxs_len] at h
    -- h : g.natDegree ≤ (q.natDegree + 2) - 1
    have hpos : q.natDegree + 2 ≥ 1 := by omega
    calc g.natDegree ≤ (q.natDegree + 2) - 1 := h
      _ = q.natDegree + 1 := by omega

  -- Step 4: max(deg f, deg g) < shares.length
  have h_max_deg : max f.natDegree g.natDegree < shares.length := by
    rw [h_shares_len, hxs_len]
    have h := max_le h_f_deg h_g_deg
    omega

  -- Step 5: Use polynomial uniqueness via Finset version
  -- Convert xs to a Finset
  let s : Finset F := xs.toFinset

  have hs_card : q.natDegree + 1 < s.card := by
    have h_card_eq : s.card = xs.length := List.toFinset_card_of_nodup hxs_distinct
    rw [h_card_eq, hxs_len]
    omega

  have h_f_agrees_on_s : ∀ x ∈ s, f.eval x = g.eval x := by
    intro x hx
    have hx_xs : x ∈ xs := List.mem_toFinset.mp hx
    exact (h_g_agrees_f x hx_xs).symm

  have h_eq : f = g := by
    -- Use eq_zero_of_natDegree_lt_card_of_eval_eq_zero' on (f - g)
    have h_diff_zero : f - g = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f - g) s
      · intro i hi
        simp only [eval_sub]
        rw [h_f_agrees_on_s i hi]
        ring
      · calc (f - g).natDegree ≤ max f.natDegree g.natDegree := natDegree_sub_le f g
          _ ≤ max (q.natDegree + 1) (q.natDegree + 1) := max_le_max h_f_deg h_g_deg
          _ = q.natDegree + 1 := max_self _
          _ < s.card := hs_card
    exact sub_eq_zero.mp h_diff_zero

  -- Step 6: Conclude
  -- g = lagrangePoly F shares by definition, and h_eq : f = g
  -- So (lagrangePoly F shares).eval 0 = g.eval 0 = f.eval 0 = secret
  have hg_def : g = lagrangePoly F shares := rfl
  rw [← hg_def, ← h_eq]
  simp only [f, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]

end CatCrypt.Examples.ShamirSecretSharing
