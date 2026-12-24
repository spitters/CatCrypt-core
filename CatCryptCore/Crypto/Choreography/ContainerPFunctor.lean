/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ContainerChor
public import Mathlib.Data.PFunctor.Univariate.Basic

/-!
# Container ≃ Mathlib's `PFunctor`

CatCrypt's `Container` (`shape × position-family`) and Mathlib's
`PFunctor` (`A × B-family`) are the same data with renamed fields.
This file makes the identification precise:

* `Container.toPFunctor`, `PFunctor.toContainer` --- explicit
  conversions
* `Container.toPFunctor_ofPFunctor`, `PFunctor.ofPFunctor_toContainer`
  --- mutual inverses
* `Container.Ext_eq_Obj` --- our `Ext` is definitionally equal to
  `PFunctor.Obj` of the converted polynomial functor
* `Container.fromPFunctor.W` --- we expose Mathlib's `W`-type
  least-fixpoint construction on the converted polynomial functor

The bridge is non-invasive: nothing in `ContainerChor.lean` or
`UnifiedContainer.lean` changes.  Consumers may use `Container`,
`PFunctor`, or freely interconvert.

## Why we keep `Container.FreeM` separate

Mathlib provides `PFunctor.W` (least fixpoint of the polynomial
functor) but does not provide a general `FreeMonad`-on-an-endofunctor
construction.  `Container.FreeM C X` differs from `PFunctor.W
C.toPFunctor` in that the leaves carry a value of type `X` and bind
extends through them.  We therefore retain `Container.FreeM` as the
appropriate construction and use Mathlib's `PFunctor` only for the
underlying polynomial-functor structure.
-/

@[expose] public section

universe u

namespace CatCrypt.Crypto.Choreography.ContainerChor

/-! ## Container ↔ PFunctor (universe-monomorphic) -/

/-- Convert a CatCrypt `Container` to a Mathlib `PFunctor` (at universe 0). -/
def Container.toPFunctor (C : Container) : PFunctor.{0, 0} :=
  ⟨C.Shape, C.Pos⟩

/-- Convert a universe-0 Mathlib `PFunctor` to a CatCrypt `Container`. -/
def Container.ofPFunctor (P : PFunctor.{0, 0}) : Container :=
  ⟨P.A, P.B⟩

/-- Round-trip: `Container.toPFunctor` followed by `Container.ofPFunctor`
is the identity on `Container`. -/
@[simp]
theorem Container.ofPFunctor_toPFunctor (C : Container) :
    Container.ofPFunctor (Container.toPFunctor C) = C := by
  cases C; rfl

/-- Round-trip: `Container.ofPFunctor` followed by `Container.toPFunctor`
is the identity on a universe-0 `PFunctor`. -/
@[simp]
theorem Container.toPFunctor_ofPFunctor (P : PFunctor.{0, 0}) :
    Container.toPFunctor (Container.ofPFunctor P) = P := by
  cases P; rfl

/-! ## Extension functor identification -/

/-- `Container.Ext` coincides definitionally with `PFunctor.Obj` of the
converted polynomial functor.  No conversion noise: a single
`unfold` reduces one to the other. -/
@[simp]
theorem Container.Ext_eq_Obj (C : Container) (X : Type) :
    C.Ext X = (C.toPFunctor.Obj X : Type) := rfl

/-- The `Container.toPFunctor` map respects the extension: applying the
extension functor on either side produces equal types. -/
theorem Container.toPFunctor_obj_eq (C : Container) (X : Type) :
    C.toPFunctor.Obj X = ((s : C.Shape) × (C.Pos s → X)) := rfl

/-! ## Functor structure inherited from `PFunctor`

Mathlib's `PFunctor.Obj` carries a `Functor` and `LawfulFunctor`
instance.  Through `Container.Ext_eq_Obj`, our `Container.Ext`
inherits this structure for free.
-/

/-- The `Functor` instance on `Container.Ext C` is the one inherited
from `PFunctor.Obj C.toPFunctor`. -/
instance Container.extFunctor (C : Container) : Functor C.Ext :=
  C.toPFunctor.instFunctorObj

/-- And the corresponding `LawfulFunctor` instance. -/
instance Container.extLawfulFunctor (C : Container) :
    LawfulFunctor C.Ext :=
  C.toPFunctor.instLawfulFunctorObj

/-! ## `W`-type fixpoint via Mathlib

For inductively-defined effectful programs without value leaves
(pure interactive programs in the Hancock--Setzer sense), Mathlib's
`PFunctor.W` provides the least fixpoint of the polynomial functor.
This is the bridge to the categorical-effects literature for the
non-value-carrying case.
-/

/-- The `W`-type (least fixpoint of the polynomial functor) of a
container, taken via Mathlib's `PFunctor.W`.  This is the type of
finite well-founded trees branching by `C.Pos`. -/
def Container.WFix (C : Container) : Type :=
  C.toPFunctor.W

end CatCrypt.Crypto.Choreography.ContainerChor
