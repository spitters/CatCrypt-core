/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FSAborts
public import CatCryptCore.Quantum.QROM.HopKeyFromCiphertext

/-!
# Averaging over a split random oracle

For a table `Hq` on a set `T` of points and a table `r`, the oracle `mergeOn T Hq r` is `Hq`
on `T` and `r` elsewhere, and `restrictOn T Hq` is the partial table of `Hq` on `T`. The partial
table programs an oracle by `progOracle`, and a bound on the average over the tables `r` of a
quantity at `(restrictOn T Hq, mergeOn T Hq r)` gives the same bound on the average over `H` of
the quantity at `(restrictOn T H, H)`.

## Main results

* `progOracle_restrictOn` — programming `r` by the restriction of `Hq` is `mergeOn T Hq r`
* `mergeOn_self` — merging a table with itself gives the table
* `sum_le_of_mergeOn` — the average over the split oracle
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Quantum.QROM

variable {m n : ℕ}

/-- The oracle `r` programmed by `Hq` restricted to `T` is `Hq` on `T` and `r` off `T`. -/
theorem progOracle_restrictOn (T : Fin m → Prop) [DecidablePred T] (Hq r : Fin m → Fin n) :
    progOracle (restrictOn T Hq) r = mergeOn T Hq r := by
  funext y
  by_cases hy : T y <;> simp [progOracle, restrictOn, mergeOn, hy]

/-- Merging a table with itself gives the table. -/
theorem mergeOn_self (T : Fin m → Prop) [DecidablePred T] (H : Fin m → Fin n) :
    mergeOn T H H = H := by
  funext y
  by_cases hy : T y <;> simp [mergeOn, hy]

/-- **Averaging over a split oracle**: if, for every table `Hq` on `T`, the average over the
tables `r` of `Φ` at `Hq` restricted to `T` and the merge of `Hq` and `r` is at most `B`,
the average over `H` of `Φ` at `H` restricted to `T` and `H` is at most `B`. -/
theorem sum_le_of_mergeOn [NeZero n] (T : Fin m → Prop) [DecidablePred T]
    (Φ : (Fin m → Option (Fin n)) → (Fin m → Fin n) → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ Hq : Fin m → Fin n, ∑ r : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
      Φ (restrictOn T Hq) (mergeOn T Hq r) ≤ B) :
    ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * Φ (restrictOn T H) H ≤ B := by
  have h3 : ∑ Hq : Fin m → Fin n, ∑ r : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
      Φ (restrictOn T Hq) (mergeOn T Hq r) ≤ (Fintype.card (Fin m → Fin n) : ℝ≥0∞) * B := by
    calc _ ≤ ∑ _Hq : Fin m → Fin n, B := Finset.sum_le_sum fun Hq _ => h Hq
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ Hq : Fin m → Fin n, ∑ _r : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
      Φ (restrictOn T Hq) Hq = (Fintype.card (Fin m → Fin n) : ℝ≥0∞) *
        ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * Φ (restrictOn T H) H := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_mergeOn T (fun p H => (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * Φ p H), h2] at h3
  exact (ENNReal.mul_le_mul_iff_right (by simp [NeZero.ne n]) (ENNReal.natCast_ne_top _)).mp h3

end CatCrypt.Quantum.QROM
