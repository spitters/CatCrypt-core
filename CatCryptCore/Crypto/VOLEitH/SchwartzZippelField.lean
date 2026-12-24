/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Core.Code
public import CatCryptCore.Prob.SDistr
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.ForkingLemma
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Schwartz-Zippel Lemma over Arbitrary Finite Fields

Generalizes `CatCrypt.Prob.SchwartzZippel` (which works over `ZMod p`) to arbitrary
finite fields. This is needed because FAEST operates over GF(2^λ), not ZMod p.

## Main results

* `schwartz_zippel_field` — Pr[φ(x) = 0] ≤ deg(φ) / |F| for φ ≠ 0
* `batch_check_schwartz_zippel` — batch check soundness: ≤ (n-1) / |F|

## References

* [Schwartz 1980, Zippel 1979]
* FAEST spec §4.3: batch verification via random linear combination
-/

@[expose] public section

namespace CatCrypt.Crypto.FAEST

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.ForkingLemma
open Polynomial
open scoped ENNReal

/-! ## Schwartz-Zippel over Finite Fields -/

/-- The Schwartz-Zippel lemma over an arbitrary finite field F. -/
theorem schwartz_zippel_field (F : Type) [Field F] [Fintype F] [DecidableEq F] [Nonempty F]
    (φ : Polynomial F) (hφ : φ ≠ 0) :
    prTrue (do let x ← SPComp.sample F
               SPComp.pure (decide (φ.eval x = 0))) Heap.empty
    ≤ (φ.natDegree : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have h1 : prTrue (do let x ← SPComp.sample F
                       SPComp.pure (decide (φ.eval x = 0))) Heap.empty =
            (Finset.univ.filter (fun x => decide (φ.eval x = 0))).card /
            (Fintype.card F : ℝ≥0∞) :=
    prTrue_sample_pure_bool (fun x => decide (φ.eval x = 0)) Heap.empty
  rw [h1]
  have h3 : (Finset.univ.filter (fun x => decide (φ.eval x = 0))).card ≤ φ.natDegree := by
    have h_subset : Finset.univ.filter (fun x => decide (φ.eval x = 0)) ⊆
                    φ.roots.toFinset := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
      rw [Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hφ]
      exact hx
    calc (Finset.univ.filter (fun x => decide (φ.eval x = 0))).card
      _ ≤ φ.roots.toFinset.card := Finset.card_le_card h_subset
      _ ≤ φ.roots.card := Multiset.toFinset_card_le φ.roots
      _ ≤ φ.natDegree := Polynomial.card_roots' φ
  gcongr

/-- Polynomial identity testing over any finite field. -/
theorem poly_identity_test_field (F : Type) [Field F] [Fintype F] [DecidableEq F] [Nonempty F]
    (φ ψ : Polynomial F) (hne : φ ≠ ψ) :
    prTrue (do let x ← SPComp.sample F
               SPComp.pure (decide (φ.eval x = ψ.eval x))) Heap.empty
    ≤ (max φ.natDegree ψ.natDegree : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have h_eq : ∀ x : F,
      decide (φ.eval x = ψ.eval x) = decide ((φ - ψ).eval x = 0) := by
    intro x; congr 1; rw [eval_sub, sub_eq_zero]
  simp_rw [h_eq]
  have h_sub_ne : φ - ψ ≠ 0 := sub_ne_zero_of_ne hne
  calc prTrue (do let x ← SPComp.sample F
                  SPComp.pure (decide ((φ - ψ).eval x = 0))) Heap.empty
    _ ≤ ((φ - ψ).natDegree : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
        schwartz_zippel_field F (φ - ψ) h_sub_ne
    _ ≤ (max φ.natDegree ψ.natDegree : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
        gcongr
        have h_deg : (φ - ψ).natDegree ≤ max φ.natDegree ψ.natDegree :=
          calc (φ - ψ).natDegree = (φ + (-ψ)).natDegree := by rw [sub_eq_add_neg]
            _ ≤ max φ.natDegree (-ψ).natDegree := natDegree_add_le φ (-ψ)
            _ = max φ.natDegree ψ.natDegree := by rw [natDegree_neg]
        rcases le_max_iff.mp h_deg with h | h
        · simp_all
        · simp_all

/-! ## Batch Check via Random Linear Combination -/

/-- Batch check soundness via Schwartz-Zippel.

    Given coefficients cᵢ with at least one nonzero, the probability that
    a random χ satisfies Σᵢ cᵢ · χⁱ = 0 is at most (n-1) / |F|. -/
theorem batch_check_schwartz_zippel (F : Type) [Field F] [Fintype F] [DecidableEq F] [Nonempty F]
    {n : ℕ} (coeffs : Fin n → F)
    (hne : ∃ i, coeffs i ≠ 0) :
    prTrue (do let χ ← SPComp.sample F
               SPComp.pure (decide (∑ i : Fin n, coeffs i * χ ^ (i : ℕ) = 0)))
           Heap.empty
    ≤ ((n : ℝ≥0∞) - 1) / (Fintype.card F : ℝ≥0∞) := by
  -- Construct the batch polynomial P(χ) = Σᵢ coeffs_i · χⁱ
  let P : Polynomial F := ∑ i : Fin n, Polynomial.C (coeffs i) * Polynomial.X ^ (i : ℕ)
  -- Rewrite the sum as evaluation of P
  have h_eval : ∀ χ : F,
      (∑ i : Fin n, coeffs i * χ ^ (i : ℕ)) = P.eval χ := by
    intro χ
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [h_eval]
  -- Show P ≠ 0
  have hP : P ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro h
    apply hi
    -- If P = 0, then P.eval (0 : F) = 0 for all field elements
    -- But more directly, the i-th coefficient of P is coeffs i
    -- Since P = 0, all coefficients are 0
    have h0 : ∀ k : ℕ, P.coeff k = 0 := fun k => by rw [h]; simp
    -- The coefficient at position i is coeffs i (by construction of P as a sum)
    -- We show this by evaluating: coeff of Σⱼ C(cⱼ) * X^j at degree i
    -- gives cᵢ (only the j=i term contributes)
    suffices P.coeff (i : ℕ) = coeffs i by rw [← this]; exact h0 _
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp_all
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne (Ne.symm hji)
      simp_all
    · simp_all
  -- Apply Schwartz-Zippel
  calc prTrue (do let χ ← SPComp.sample F
                  SPComp.pure (decide (P.eval χ = 0))) Heap.empty
    _ ≤ (P.natDegree : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
        schwartz_zippel_field F P hP
    _ ≤ ((n : ℝ≥0∞) - 1) / (Fintype.card F : ℝ≥0∞) := by
        gcongr
        -- P.natDegree ≤ n - 1
        have hdeg : P.natDegree ≤ n - 1 := by
          apply le_trans (Polynomial.natDegree_sum_le _ _)
          apply Finset.sup_le
          intro i _
          apply le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
          grind
        exact_mod_cast hdeg

end CatCrypt.Crypto.FAEST
