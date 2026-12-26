/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.ClassicalLiftSys
import CatCryptCore.Relational.Approx

/-!
# Losslessness of the diagonal subinstrument of a distribution

The diagonal subinstrument `SubInstrument.ofSDistr μ` of a distribution without failure mass
preserves the trace.

## Main results

- `Quantum.SubInstrument.lossless_ofSDistr`: `ofSDistr μ` is lossless when `μ none = 0`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Prob
open scoped ENNReal ComplexOrder

namespace Quantum.SubInstrument

/-- The diagonal subinstrument of a distribution without failure mass is lossless. -/
theorem lossless_ofSDistr {R α : Type} [Fintype R] (μ : CatCrypt.Prob.SDistr α) (h : μ none = 0) :
    (ofSDistr μ : SubInstrument R R α).Lossless := by
  intro ρ
  rw [(ofSDistr μ : SubInstrument R R α).isCPTNIFamily.familyTrace_apply]
  have hs : ∑' a, μ (some a) = 1 := μ.tsum_some_eq_one_of_none_zero h
  simp only [ofSDistr_branch, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.trace_smul, smul_eq_mul]
  rw [tsum_mul_right, ← Complex.ofReal_tsum,
    ← ENNReal.tsum_toReal_eq (fun i => PMF.apply_ne_top μ _), hs]
  simp

end Quantum.SubInstrument
