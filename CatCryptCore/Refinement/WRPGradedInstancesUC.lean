/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPGradedLevel
public import CatCryptCore.Crypto.UCMonad

/-!
# The graded level of a UC monad with a metric

For every monad `T` with a pseudometric on Kleisli morphisms (`UCMonadMetric T`), Kleisli
morphisms `α → T β` with the squares `ucSdist top bot ≤ ε` form a `[0, ∞]`-graded level with
horizontal composition: the composite is Kleisli composition and horizontal pasting adds grades.
The squares of this level are symmetric.

## Main definitions

* `ucMetricLevel T`: the graded level of Kleisli morphisms of `T`.

## Main results

* `ucMetricLevel_sq_symm`: the squares of `ucMetricLevel T` are symmetric.

## Search words

graded level, graded double category, Lawvere metric, statistical distance, Kleisli composition,
UC monad, pseudometric, symmetric
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPGradedInstances

open UCMonad CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal

variable (T : Type → Type) [UCMonadMetric T]

/-- The graded level of Kleisli morphisms of a UC monad with a metric: the square of grade `ε`
with top `f` and bottom `g` is `ucSdist f g ≤ ε`, the composite is Kleisli composition, and
horizontal pasting adds grades. -/
def ucMetricLevel : GradedLevelH (fun α β : Type => α → T β) ℝ≥0∞ where
  Sq ε f g := UCMonadMetric.ucSdist f g ≤ ε
  id f := (UCMonadMetric.ucSdist_self f).le
  mono h hε := h.trans hε
  vcomp {_ _ _ _ f₁ f₂ f₃} h₁ h₂ :=
    (UCMonadMetric.ucSdist_triangle f₁ f₂ f₃).trans (add_le_add h₁ h₂)
  comp f₁ f₂ := fun a => f₁ a >>= f₂
  hgrade ε₁ ε₂ := ε₁ + ε₂
  hcomp {_ _ _ _ _ top₁ bot₁ top₂ bot₂} h₁ h₂ := ucSdist_comp_add top₁ bot₁ top₂ bot₂ h₁ h₂

variable {T}

/-- The squares of the graded level of a UC monad with a metric are symmetric. -/
theorem ucMetricLevel_sq_symm {α β : Type} {ε : ℝ≥0∞} {f g : α → T β}
    (h : (ucMetricLevel T).Sq ε f g) : (ucMetricLevel T).Sq ε g f :=
  (UCMonadMetric.ucSdist_sym g f).trans_le h

end CatCrypt.Refinement.WRPGradedInstances
