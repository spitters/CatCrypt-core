/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Rabin's irreducibility criterion and Horner evaluation as a polynomial

Polynomial facts over Mathlib notions: Rabin's criterion for a polynomial of degree `128` over
`ZMod 2`, and the polynomial whose value at `H` is the Horner recurrence `Sⱼ = (Sⱼ₋₁ + Xⱼ) · H`,
with its degree, its coefficients and the bound on the number of its roots.

## Main definitions

* `hornerFold` — the Horner recurrence of a list at a point
* `polyRev` — the polynomial of a reversed input list

## Main results

* `irreducible_of_rabin` — Rabin's criterion at degree `128` over `ZMod 2`
* `eval_polyRev` — `polyRev` evaluates to the Horner recurrence
* `polyRev_sub_sub_C_ne_zero` — distinct lists give a non-constant difference
* `card_filter_eval_eq_zero_le` — a nonzero polynomial has at most `natDegree` roots

## References

* Rabin — Probabilistic Algorithms in Finite Fields, SIAM J. Comput. 9 (1980)
* McGrew, Viega — The Security and Performance of the Galois/Counter Mode (GCM) of Operation,
  INDOCRYPT 2004, Lemma 2
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.AESGCMSIV

open Polynomial

/-! ## Characteristic two -/

/-- `2 = 0` in `GF(2)[x]`. -/
theorem two_eq_zero_zmod2X : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

/-! ## Irreducibility (Rabin's criterion) -/

/-- `n` squarings are the power `2ⁿ`. -/
theorem iterate_sq_eq_pow {R : Type*} [Monoid R] (n : ℕ) (x : R) :
    (fun y : R => y ^ 2)^[n] x = x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

/-- Rabin's criterion at degree 128 over `ZMod 2`: a polynomial `P` of degree 128 is
irreducible when its root `α` in `AdjoinRoot P` satisfies `α^(2^128) = α` and
`α^(2^64) + α` is a unit. -/
theorem irreducible_of_rabin {P : (ZMod 2)[X]} (hdeg : P.natDegree = 128)
    (h1 : AdjoinRoot.root P ^ (2 ^ 128) = AdjoinRoot.root P)
    (h2 : IsUnit (AdjoinRoot.root P ^ (2 ^ 64) + AdjoinRoot.root P)) : Irreducible P := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  have key : ∀ g : (ZMod 2)[X], g ∣ P → ¬ IsUnit g → g.natDegree ≤ 64 → False := by
    intro g hgP hgu hg64
    have hg0 : g ≠ 0 := by rintro rfl; exact hP0 (zero_dvd_iff.mp hgP)
    obtain ⟨f, hf, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    have hfP : f ∣ P := hfg.trans hgP
    have hd0 : 0 < f.natDegree := hf.natDegree_pos
    have hd64 : f.natDegree ≤ 64 := (natDegree_le_of_dvd hfg hg0).trans hg64
    have hf0 : f ≠ 0 := hf.ne_zero
    have : Fact (Irreducible f) := ⟨hf⟩
    set K := AdjoinRoot f
    have heval : eval₂ (algebraMap (ZMod 2) K) (AdjoinRoot.root f) P = 0 := by
      obtain ⟨c, hc⟩ := hfP
      rw [hc, eval₂_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, zero_mul]
    set ψ := AdjoinRoot.lift (algebraMap (ZMod 2) K) (AdjoinRoot.root f) heval
    have hψ : ψ (AdjoinRoot.root P) = AdjoinRoot.root f := AdjoinRoot.lift_root heval
    have hα1 := congrArg ψ h1
    rw [map_pow, hψ] at hα1
    have hα2 := h2.map ψ
    rw [map_add, map_pow, hψ] at hα2
    let pb := AdjoinRoot.powerBasis hf0
    have : Module.Finite (ZMod 2) K := pb.finite
    have : Finite K := Module.finite_of_finite (ZMod 2)
    let : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = 2 ^ f.natDegree := by
      rw [Module.card_fintype pb.basis, ZMod.card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]
    have hα3 : AdjoinRoot.root f ^ (2 ^ f.natDegree) = AdjoinRoot.root f := by
      rw [← hcard]; exact FiniteField.pow_card _
    have hp1 : Function.IsPeriodicPt (fun y : K => y ^ 2) 128 (AdjoinRoot.root f) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_sq_eq_pow]; exact hα1
    have hp2 : Function.IsPeriodicPt (fun y : K => y ^ 2) f.natDegree (AdjoinRoot.root f) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_sq_eq_pow]; exact hα3
    have hgcd : ∀ d < 65, 0 < d → Nat.gcd 128 d ∣ 64 := by decide
    have hp3 := (hp1.gcd hp2).trans_dvd (hgcd _ (by omega) hd0)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_sq_eq_pow] at hp3
    rw [hp3] at hα2
    have h2K : (2 : K) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) K) 2]
      exact (congrArg (algebraMap (ZMod 2) K) (rfl : (2 : ZMod 2) = 0)).trans (map_zero _)
    rw [← two_mul, h2K, zero_mul] at hα2
    exact not_isUnit_zero hα2
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hne
    rw [not_or] at hne
    have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by simpa using hab)
    have hb0 : b ≠ 0 := by rintro rfl; exact hP0 (by simpa using hab)
    have hsum : a.natDegree + b.natDegree = 128 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    rcases le_total a.natDegree 64 with ha | ha
    · exact key a ⟨b, hab⟩ hne.1 ha
    · exact key b ⟨a, by rw [hab, mul_comm]⟩ hne.2 (by omega)

/-! ## Horner evaluation as a polynomial -/

section Horner

variable {F : Type} [Field F]

/-- The Horner recurrence `S₀ = 0`, `Sⱼ = (Sⱼ₋₁ + Xⱼ) · H` over a field. -/
def hornerFold (H : F) (xs : List F) : F :=
  xs.foldl (fun y x => (y + x) * H) 0

/-- The polynomial of a reversed input list: `polyRev [xₘ, …, x₁]` evaluates at `H` to
`hornerFold H [x₁, …, xₘ] = Σ xᵢ Hᵐ⁻ⁱ⁺¹`. -/
noncomputable def polyRev : List F → F[X]
  | [] => 0
  | x :: xs => X * (polyRev xs + C x)

/-- `polyRev` evaluates to the Horner recurrence of the reversed list. -/
theorem eval_polyRev (H : F) (xs : List F) : (polyRev xs).eval H = hornerFold H xs.reverse := by
  induction xs with
  | nil => simp [polyRev, hornerFold]
  | cons x xs ih =>
    simp only [polyRev, eval_mul, eval_X, eval_add, eval_C, ih, List.reverse_cons, hornerFold,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    ring

/-- `polyRev` has no constant coefficient. -/
theorem coeff_zero_polyRev (xs : List F) : (polyRev xs).coeff 0 = 0 := by
  cases xs <;> simp [polyRev]

/-- The coefficient of `X^(i+1)` in `polyRev xs` is the `i`-th element of `xs`. -/
theorem coeff_succ_polyRev (xs : List F) (i : ℕ) :
    (polyRev xs).coeff (i + 1) = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [polyRev]
  | cons x xs ih =>
    simp only [polyRev, coeff_X_mul, coeff_add, coeff_C]
    cases i with
    | zero => simp [coeff_zero_polyRev]
    | succ i => simp [ih]

/-- `polyRev xs` has degree at most the length of `xs`. -/
theorem natDegree_polyRev_le (xs : List F) : (polyRev xs).natDegree ≤ xs.length := by
  induction xs with
  | nil => simp [polyRev]
  | cons x xs ih =>
    simp only [polyRev, List.length_cons]
    refine (natDegree_mul_le).trans ?_
    have h1 : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
    have h2 := (natDegree_add_le (polyRev xs) (C x)).trans (max_le ih (by simp))
    omega

/-- For distinct lists that have equal length or distinct first elements, the difference
of their polynomials is not a constant. -/
theorem polyRev_sub_sub_C_ne_zero {r₁ r₂ : List F} (hne : r₁ ≠ r₂)
    (hlen : r₁.getD 0 0 = r₂.getD 0 0 → r₁.length = r₂.length) (δ : F) :
    polyRev r₁ - polyRev r₂ - C δ ≠ 0 := by
  intro h0
  have hcoeff : ∀ i, r₁.getD i 0 = r₂.getD i 0 := fun i => by
    have := congrArg (fun p : Polynomial F => p.coeff (i + 1)) h0
    simpa [coeff_succ_polyRev, sub_eq_zero] using this
  have hl := hlen (hcoeff 0)
  refine hne (List.ext_getElem hl fun i h₁ h₂ => ?_)
  simpa [List.getD_eq_getElem?_getD, h₁, h₂] using hcoeff i

/-- A nonzero polynomial over a finite field vanishes at most at `natDegree` points. -/
theorem card_filter_eval_eq_zero_le [Fintype F] [DecidableEq F] (Q : F[X]) (hQ : Q ≠ 0) :
    (Finset.univ.filter fun H => Q.eval H = 0).card ≤ Q.natDegree := by
  calc _ ≤ Q.roots.toFinset.card :=
        Finset.card_le_card fun H hH => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
          simpa [Multiset.mem_toFinset, mem_roots hQ] using hH
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q

end Horner

end CatCrypt.Crypto.Constructions.AESGCMSIV
