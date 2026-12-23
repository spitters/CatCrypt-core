/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Unary.ExpectedCost
public import CatCryptCore.Unary.ExpectationVCGenGrind
import all CatCryptCore.Unary.ExpectedCost

/-!
# `grind` annotations for expected cost

The expected-cost rules that verification conditions of `CostComp` programs cite are
registered with `grind`, together with `wpE_congr`, so that the conditions left by `vcgen`
on the upper-bound instance close by `grind` after the bridge of
`CatCryptCore.Unary.ExpectationVCGenGrind`.

## Main definitions

None.

## Main results

* `grind` attributes on `ecost_pure`, `ecost_charge`, `ecost_fail`, `ecost_bind_le` and
  `wpE_congr`
* `CatCrypt.Unary.ecost_eq_wpE`: unfolding of `ecost` to `wpE`, a `grind` equation
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Unary

open CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

/-- Unfolding of `ecost` to the weakest preexpectation of the cost projection, so that `grind`
treats a bound on `ecost` of a program through the `wpE` rules. -/
@[grind =]
theorem ecost_eq_wpE {α : Type} (c : CostComp α) (h : Heap) :
    ecost c h = wpE c (fun p _ => (p.2 : ℝ≥0∞)) h := by
  unfold ecost; rfl

attribute [grind =] ecost_pure ecost_charge ecost_fail
attribute [grind ←] wpE_congr ecost_bind_le

example (n : ℕ) (f : Unit → CostComp Unit) (h : Heap)
    (hf : ∀ a h', ecost (f a) h' = 0) :
    ecost (CostComp.bind (CostComp.charge n) f) h ≤ n := by
  have h1 := ecost_bind_le (CostComp.charge n) f h
  simp only [hf] at h1
  simpa [wpE_zero] using h1

end CatCrypt.Unary
