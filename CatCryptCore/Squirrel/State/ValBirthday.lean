/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.ValFml
public import CatCryptCore.Squirrel.Structural

/-!
# Collisions of the names of one symbol

The names of a symbol `s` collide, two distinct indices with the same value, at a fraction of
the valuations at most `|Idx s|² / |Val s|`: the birthday bound of the names.

## Main results

* `valFailFrac_mono` — a weaker condition fails at a smaller fraction of the valuations.
* `sum_valuation_set` — summing over the valuations is summing over the valuations with the
  value of one name set to every value.
* `valFailFrac_eq_le` — two distinct names of a symbol have the same value at a fraction
  `1 / |Val s|` of the valuations.
* `valFailFrac_inj_le` — the names of a symbol collide at a fraction at most
  `|Idx s|² / |Val s|` of the valuations.
* `valFailFrac_eq_of_set_le`, `valFailFrac_inj_of_set_le` — the same bounds for functions of the
  valuation that one name of each changes injectively and that the names of the others leave.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open scoped ENNReal

variable {N : NameSig}

/-- A condition `b'` implied by `b` fails at a fraction of the valuations at most that of `b`. -/
theorem valFailFrac_mono {b b' : NameVal N → Bool} (h : ∀ ν, b ν = true → b' ν = true) :
    valFailFrac b' ≤ valFailFrac b := by
  unfold valFailFrac
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast Finset.card_le_card fun ν hν => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
    cases hb : b ν
    · rfl
    · simp [h ν hb] at hν

/-- **Resampling one name in a sum.** The sum of `f` over the valuations, times the number of
values of `s`, is the sum over the valuations and the values `w` of `f` at the valuation with
the value of `s[y]` set to `w`. -/
theorem sum_valuation_set (s : N.Sym) (y : N.Idx s) (f : NameVal N → ℝ≥0∞) :
    ∑ ν : NameVal N, ∑ w : N.Val s, f (ν.set s y w) =
      Fintype.card (N.Val s) * ∑ ν : NameVal N, f ν := by
  have h := Fintype.sum_equiv (resampleEquiv s y) (fun p => f (p.1.set s y p.2))
    (fun p => f p.1) fun p => by simp [resampleEquiv, NameVal.set]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

open Classical in
/-- **Two names of a symbol agree** at a fraction `1 / |Val s|` of the valuations, when their
indices differ. -/
theorem valFailFrac_eq_le (s : N.Sym) {y y' : N.Idx s} (hy : y ≠ y') :
    valFailFrac (fun ν : NameVal N => !decide (ν s y = ν s y')) ≤
      1 / Fintype.card (N.Val s) := by
  have h := sum_valuation_set s y (fun ν => if ν s y = ν s y' then 1 else 0)
  have hset : ∀ (ν : NameVal N) (w : N.Val s), (ν.set s y w) s y = w ∧
      (ν.set s y w) s y' = ν s y' := fun ν w => by
    simp [NameVal.set, Function.update_of_ne (Ne.symm hy)]
  simp only [hset, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_boole] at h
  have hV0 : (Fintype.card (N.Val s) : ℝ≥0∞) ≠ 0 := by simp
  have hVt : (Fintype.card (N.Val s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold valFailFrac
  simp only [Bool.not_eq_false', decide_eq_true_eq]
  rw [h]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]

open Classical in
/-- **The birthday bound of the names of a symbol.** The names of the symbol `s` take pairwise
distinct values except at a fraction at most `|Idx s|² / |Val s|` of the valuations. -/
theorem valFailFrac_inj_le (s : N.Sym) :
    valFailFrac (fun ν : NameVal N => decide (Function.Injective (ν s))) ≤
      ((Fintype.card (N.Idx s) * Fintype.card (N.Idx s) : ℕ) : ℝ≥0∞) /
        Fintype.card (N.Val s) := by
  have hsub : (Finset.univ.filter fun ν : NameVal N =>
      decide (Function.Injective (ν s)) = false) ⊆
      (Finset.univ : Finset (N.Idx s)).offDiag.biUnion fun p =>
        Finset.univ.filter fun ν : NameVal N => (!decide (ν s p.1 = ν s p.2)) = false := by
    intro ν hν
    have hni : ¬ Function.Injective (ν s) := fun hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
      simp [hi] at hν
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨y, y', he, hne⟩ := hni
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_filter, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨(y, y'), hne, he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc valFailFrac (fun ν : NameVal N => decide (Function.Injective (ν s)))
      ≤ ∑ p ∈ (Finset.univ : Finset (N.Idx s)).offDiag,
          valFailFrac (fun ν : NameVal N => !decide (ν s p.1 = ν s p.2)) := by
        unfold valFailFrac
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        gcongr
        exact_mod_cast hcard
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (N.Idx s)).offDiag, 1 / (Fintype.card (N.Val s) : ℝ≥0∞) :=
        Finset.sum_le_sum fun p hp => valFailFrac_eq_le s (Finset.mem_offDiag.1 hp).2.2
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        gcongr
        have := Finset.offDiag_card (Finset.univ : Finset (N.Idx s))
        rw [Finset.card_univ] at this
        omega

open Classical in
/-- **Two functions of the valuation agree** at a fraction at most `1 / |Val s|` of the
valuations, when setting the value of the name `s[y]` changes the first injectively and leaves
the second. -/
theorem valFailFrac_eq_of_set_le {β : Type} (s : N.Sym) (y : N.Idx s) (f g : NameVal N → β)
    (hf : ∀ ν : NameVal N, Function.Injective fun w => f (ν.set s y w))
    (hg : ∀ (ν : NameVal N) w, g (ν.set s y w) = g ν) :
    valFailFrac (fun ν : NameVal N => !decide (f ν = g ν)) ≤
      1 / Fintype.card (N.Val s) := by
  have h := sum_valuation_set s y (fun ν => if f ν = g ν then (1 : ℝ≥0∞) else 0)
  simp only [hg, Finset.sum_boole] at h
  have hle : ∀ ν : NameVal N,
      ((Finset.univ.filter fun w : N.Val s => f (ν.set s y w) = g ν).card : ℝ≥0∞) ≤ 1 := by
    intro ν
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => hf ν (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ha.trans hb.symm)
  have hsum := Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) => hle ν
  rw [h] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  have hV0 : (Fintype.card (N.Val s) : ℝ≥0∞) ≠ 0 := by simp
  have hVt : (Fintype.card (N.Val s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold valFailFrac
  simp only [Bool.not_eq_false', decide_eq_true_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ((Finset.univ.filter fun ν : NameVal N => f ν = g ν).card : ℝ≥0∞)
      = 1 / Fintype.card (N.Val s) * (Fintype.card (N.Val s) *
          (Finset.univ.filter fun ν : NameVal N => f ν = g ν).card) := by
        rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
    _ ≤ 1 / Fintype.card (N.Val s) * Fintype.card (NameVal N) := by gcongr

open Classical in
/-- **The birthday bound of a family of functions of the valuation.** The functions `f i` take
pairwise distinct values except at a fraction at most `|ι|² / |Val s|` of the valuations, when
setting the value of the name `s[y i]` changes `f i` injectively and leaves every other `f i'`. -/
theorem valFailFrac_inj_of_set_le {ι β : Type} [Fintype ι] (s : N.Sym) (y : ι → N.Idx s)
    (f : ι → NameVal N → β)
    (hf : ∀ i (ν : NameVal N), Function.Injective fun w => f i (ν.set s (y i) w))
    (hg : ∀ i i', i ≠ i' → ∀ (ν : NameVal N) w, f i' (ν.set s (y i) w) = f i' ν) :
    valFailFrac (fun ν : NameVal N => decide (Function.Injective fun i => f i ν)) ≤
      ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  have hsub : (Finset.univ.filter fun ν : NameVal N =>
      decide (Function.Injective fun i => f i ν) = false) ⊆
      (Finset.univ : Finset ι).offDiag.biUnion fun p =>
        Finset.univ.filter fun ν : NameVal N => (!decide (f p.1 ν = f p.2 ν)) = false := by
    intro ν hν
    have hni : ¬ Function.Injective fun i => f i ν := fun hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
      simp [hi] at hν
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, i', he, hne⟩ := hni
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_filter, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨(i, i'), hne, he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc valFailFrac (fun ν : NameVal N => decide (Function.Injective fun i => f i ν))
      ≤ ∑ p ∈ (Finset.univ : Finset ι).offDiag,
          valFailFrac (fun ν : NameVal N => !decide (f p.1 ν = f p.2 ν)) := by
        unfold valFailFrac
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        gcongr
        exact_mod_cast hcard
    _ ≤ ∑ _p ∈ (Finset.univ : Finset ι).offDiag, 1 / (Fintype.card (N.Val s) : ℝ≥0∞) :=
        Finset.sum_le_sum fun p hp => valFailFrac_eq_of_set_le s (y p.1) (f p.1) (f p.2)
          (hf p.1) (hg p.1 p.2 (Finset.mem_offDiag.1 hp).2.2)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        gcongr
        have := Finset.offDiag_card (Finset.univ : Finset ι)
        rw [Finset.card_univ] at this
        omega

end CatCrypt.Crypto.SquirrelLogic
