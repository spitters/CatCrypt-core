/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ContainerPFunctor
public import Cslib.Foundations.Data.PFunctor.Free
public import Mathlib.Logic.Equiv.Defs

/-!
# The free monad on a `PFunctor` and `Container.FreeM`

Cslib defines the free monad `PFunctor.FreeM P α` on a polynomial functor, with
constructors `pure` and `liftBind`, its `Monad` and `LawfulMonad` instances, and the
universal property `PFunctor.FreeM.liftM`. This file relates it to CatCrypt's
`Container.FreeM` along the `Container.toPFunctor` bridge.

## Main definitions

* `Container.FreeM.toPFunctorFreeM` and `PFunctor.FreeM.toContainerFreeM`: the
  translations in both directions.
* `Container.FreeM.equivPFunctorFreeM`: the packaged `Equiv`.

## Main results

* `Container.FreeM.toPFunctorFreeM_bind`: the translation preserves `bind`.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Bridge to `Container.FreeM`

`Container.FreeM C α` and `PFunctor.FreeM C.toPFunctor α` are isomorphic by
copying constructors across: `ret` corresponds to `pure` and `op` to `liftBind`.
-/

namespace CatCrypt.Crypto.Choreography.ContainerChor

/-- Translate a `Container.FreeM` into the corresponding `PFunctor.FreeM`
    via the `Container.toPFunctor` bridge. -/
def Container.FreeM.toPFunctorFreeM {C : Container} {α : Type} :
    Container.FreeM C α → PFunctor.FreeM C.toPFunctor α
  | .ret a => .pure a
  | .op s k => .liftBind s (fun p => Container.FreeM.toPFunctorFreeM (k p))

end CatCrypt.Crypto.Choreography.ContainerChor

namespace PFunctor.FreeM

open CatCrypt.Crypto.Choreography.ContainerChor

/-- Translate a `PFunctor.FreeM` over a converted container back into a
    `Container.FreeM`. -/
def toContainerFreeM {C : Container} {α : Type} :
    PFunctor.FreeM C.toPFunctor α → Container.FreeM C α
  | .pure a => .ret a
  | .liftBind s k => .op s (fun p => toContainerFreeM (k p))

end PFunctor.FreeM

namespace CatCrypt.Crypto.Choreography.ContainerChor

/-- Round-trip: `toContainerFreeM ∘ toPFunctorFreeM = id`. -/
theorem Container.FreeM.toContainerFreeM_toPFunctorFreeM {C : Container}
    {α : Type} (m : Container.FreeM C α) :
    PFunctor.FreeM.toContainerFreeM (Container.FreeM.toPFunctorFreeM m) = m := by
  induction m with
  | ret _ => rfl
  | op s k ih =>
    simp only [Container.FreeM.toPFunctorFreeM, PFunctor.FreeM.toContainerFreeM]
    congr 1
    funext p
    exact ih p

/-- Round-trip: `toPFunctorFreeM ∘ toContainerFreeM = id`. -/
theorem PFunctor.FreeM.toPFunctorFreeM_toContainerFreeM {C : Container}
    {α : Type} (m : PFunctor.FreeM C.toPFunctor α) :
    Container.FreeM.toPFunctorFreeM (PFunctor.FreeM.toContainerFreeM m) = m := by
  induction m using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind s k ih =>
    simp only [Container.FreeM.toPFunctorFreeM, PFunctor.FreeM.toContainerFreeM]
    congr 1
    funext p
    exact ih p

/-- The packaged isomorphism between `Container.FreeM C α` and
    `PFunctor.FreeM C.toPFunctor α`. -/
def Container.FreeM.equivPFunctorFreeM (C : Container) (α : Type) :
    Container.FreeM C α ≃ PFunctor.FreeM C.toPFunctor α where
  toFun := Container.FreeM.toPFunctorFreeM
  invFun := PFunctor.FreeM.toContainerFreeM
  left_inv := Container.FreeM.toContainerFreeM_toPFunctorFreeM
  right_inv := PFunctor.FreeM.toPFunctorFreeM_toContainerFreeM

/-- The bridge sends `ret` to `pure`. -/
@[simp] theorem Container.FreeM.toPFunctorFreeM_ret {C : Container} {α : Type}
    (a : α) :
    Container.FreeM.toPFunctorFreeM (C := C) (.ret a) = .pure a := rfl

/-- The bridge sends `op` to `liftBind`. -/
@[simp] theorem Container.FreeM.toPFunctorFreeM_op {C : Container} {α : Type}
    (s : C.Shape) (k : C.Pos s → Container.FreeM C α) :
    Container.FreeM.toPFunctorFreeM (.op s k) =
      .liftBind s (fun p => Container.FreeM.toPFunctorFreeM (k p)) := rfl

/-- The bridge is a monad morphism: it preserves `bind`. -/
theorem Container.FreeM.toPFunctorFreeM_bind {C : Container} {α β : Type}
    (m : Container.FreeM C α) (f : α → Container.FreeM C β) :
    Container.FreeM.toPFunctorFreeM (m.bind f) =
      PFunctor.FreeM.bind (Container.FreeM.toPFunctorFreeM m)
        (fun a => Container.FreeM.toPFunctorFreeM (f a)) := by
  induction m with
  | ret a => rfl
  | op s k ih =>
    simp only [Container.FreeM.bind, Container.FreeM.toPFunctorFreeM,
      PFunctor.FreeM.bind]
    congr 1
    funext p
    exact ih p

end CatCrypt.Crypto.Choreography.ContainerChor
