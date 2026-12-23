/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Order.Quantale

/-!
# The quantale of submodules of an algebra

The submodules of an algebra, ordered by inclusion and multiplied by the span of the products,
form a quantale: the multiplication distributes over arbitrary suprema on both sides. For the
algebra of square complex matrices this is the quantale of operator spaces.

## Main results

* `Submodule.instIsQuantale`: the submodules of an algebra form a quantale.

## References

* C. J. Mulvey, *&*, Rendiconti del Circolo Matematico di Palermo, Supplemento 12, 1986.
-/

@[expose] public section

set_option autoImplicit false

namespace Submodule

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The submodules of an algebra form a quantale. -/
instance instIsQuantale : IsQuantale (Submodule R A) where
  mul_sSup_distrib I s := by
    simp only [sSup_eq_iSup, Submodule.mul_iSup]
  sSup_mul_distrib s I := by
    simp only [sSup_eq_iSup, Submodule.iSup_mul]

end Submodule
