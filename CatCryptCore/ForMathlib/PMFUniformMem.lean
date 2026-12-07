/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.PMFUniformDefs

/-!
# The uniform probability of a finite set

## Main results

* `PMF.tsum_uniformFintype_ite_mem` — under the uniform distribution on a finite type, a finite
  set has probability its size over the size of the type.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace PMF

/-- Under the uniform distribution on `D`, the set `S` has probability `|S| / |D|`. -/
theorem tsum_uniformFintype_ite_mem {D : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    (S : Finset D) :
    ∑' r, PMF.uniformFintype D r * (if r ∈ S then 1 else 0) =
      (S.card : ℝ≥0∞) / Fintype.card D := by
  rw [tsum_fintype]
  simp [PMF.uniformFintype_apply, Finset.sum_ite_mem, div_eq_mul_inv]

end PMF
