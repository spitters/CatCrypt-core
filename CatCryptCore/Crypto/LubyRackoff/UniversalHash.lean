/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleCollision

/-!
# The hash `(a, b) ↦ a + f b` of a uniform function

For a uniform function `f : B → W` into a finite additive group, two distinct points `(a, b)`,
`(a', b')` of `W × B` have equal hashes `a + f b = a' + f b'` with probability at most `1 / |W|`,
so the map `(a, b) ↦ a + f b` is a universal hash. A list of `m` distinct points has two equal
hashes with probability at most `m (m - 1) / 2 / |W|`.

## Main results

* `uniform_toOuterMeasure_add_eq_le`: the pair bound.
* `uniform_toOuterMeasure_not_nodup_map_add_le`: the collision bound for a list.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open scoped ENNReal

variable {B W : Type} [Fintype B] [DecidableEq B] [AddCommGroup W] [Fintype W] [Nonempty W]

/-- For a uniform function `f : B → W` and distinct points `(a, b) ≠ (a', b')`, the hashes
`a + f b` and `a' + f b'` agree with probability at most `1 / |W|`. -/
theorem uniform_toOuterMeasure_add_eq_le (x y : W × B) (hxy : x ≠ y) :
    (PMF.uniformFintype (B → W)).toOuterMeasure {f | x.1 + f x.2 = y.1 + f y.2} ≤
      (Fintype.card W : ℝ≥0∞)⁻¹ := by
  by_cases hb : x.2 = y.2
  · have hempty : {f : B → W | x.1 + f x.2 = y.1 + f y.2} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hb, add_left_inj]
      intro ha
      exact hxy (Prod.ext ha hb)
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  · classical
    rw [← PMF.bind_pure (PMF.uniformFintype (B → W)),
      OracleAdv.uniform_bind_eq_bind_update x.2 PMF.pure]
    simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
      Function.update_self, Function.update_of_ne (Ne.symm hb)]
    calc ∑' r, PMF.uniformFintype W r * ∑' g, PMF.uniformFintype (B → W) g *
          (if x.1 + r = y.1 + g y.2 then 1 else 0)
        = ∑' g, PMF.uniformFintype (B → W) g * ∑' r, PMF.uniformFintype W r *
          (if r = y.1 + g y.2 - x.1 then 1 else 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun g => tsum_congr fun r => ?_
          rw [eq_sub_iff_add_eq']
          ring
      _ = ∑' g, PMF.uniformFintype (B → W) g * (Fintype.card W : ℝ≥0∞)⁻¹ := by
          refine tsum_congr fun g => ?_
          simp only [mul_ite, mul_one, mul_zero, PMF.uniformFintype_apply, tsum_ite_eq]
      _ ≤ _ := le_of_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

/-- For a uniform function `f : B → W`, a point `x` of `W × B` outside the list `l` has the hash
of a point of `l` with probability at most `|l| / |W|`. -/
theorem uniform_toOuterMeasure_mem_map_add_le (x : W × B) (l : List (W × B)) (hx : x ∉ l) :
    (PMF.uniformFintype (B → W)).toOuterMeasure
        {f | x.1 + f x.2 ∈ l.map fun y => y.1 + f y.2} ≤
      l.length * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxl : x ∉ l := fun h => hx (List.mem_cons_of_mem _ h)
    calc _ ≤ (PMF.uniformFintype (B → W)).toOuterMeasure
          ({f | x.1 + f x.2 = y.1 + f y.2} ∪ {f | x.1 + f x.2 ∈ l.map fun y => y.1 + f y.2}) :=
          MeasureTheory.measure_mono fun f hf => by
            simp only [List.map_cons, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union] at hf ⊢
            exact hf
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ (Fintype.card W : ℝ≥0∞)⁻¹ + l.length * (Fintype.card W : ℝ≥0∞)⁻¹ :=
          add_le_add (uniform_toOuterMeasure_add_eq_le x y hxy) (ih hxl)
      _ = _ := by
          rw [List.length_cons]
          push_cast
          ring

/-- The collision bound of a list in the form of a sum: `∑ i < m, i / |W|`. -/
theorem uniform_toOuterMeasure_not_nodup_map_add_le_sum (l : List (W × B)) (hl : l.Nodup) :
    (PMF.uniformFintype (B → W)).toOuterMeasure
        {f | ¬ (l.map fun x => x.1 + f x.2).Nodup} ≤
      ((∑ i ∈ Finset.range l.length, i : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    calc _ ≤ (PMF.uniformFintype (B → W)).toOuterMeasure
          ({f | x.1 + f x.2 ∈ l.map fun y => y.1 + f y.2} ∪
            {f | ¬ (l.map fun x => x.1 + f x.2).Nodup}) :=
          MeasureTheory.measure_mono fun f hf => by
            simp only [List.map_cons, List.nodup_cons, Set.mem_ofPred_eq, Set.mem_union,
              not_and_or, not_not] at hf ⊢
            exact hf
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ l.length * (Fintype.card W : ℝ≥0∞)⁻¹ +
          ((∑ i ∈ Finset.range l.length, i : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ :=
          add_le_add (uniform_toOuterMeasure_mem_map_add_le x l hl.1) (ih hl.2)
      _ = _ := by
          rw [List.length_cons, Finset.sum_range_succ]
          push_cast
          ring

/-- For a uniform function `f : B → W` and a list `l` of `m` distinct points of `W × B`, two
hashes `a + f b` of points of `l` agree with probability at most `m (m - 1) / 2 / |W|`. -/
theorem uniform_toOuterMeasure_not_nodup_map_add_le (l : List (W × B)) (hl : l.Nodup) :
    (PMF.uniformFintype (B → W)).toOuterMeasure
        {f | ¬ (l.map fun x => x.1 + f x.2).Nodup} ≤
      ((l.length * (l.length - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W := by
  rw [ENNReal.div_eq_inv_mul, mul_comm, ← Finset.sum_range_id]
  exact uniform_toOuterMeasure_not_nodup_map_add_le_sum l hl

end CatCrypt.Crypto
