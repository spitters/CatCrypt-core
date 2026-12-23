/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RustMFail
public import CatCryptCore.Refinement.WRPGradedInstances

/-!
# `RustM` failure refinement and the graded level of `SPComp`

`liftRust` embeds `RustM` into `SPComp`, sending a failure and divergence to the zero
sub-distribution. A `RustM` function that refines a pure function `f` everywhere lifts to a
square of grade `0` of the graded level `spcompLevel` of `SPComp` families, with top
`SPComp.pure ∘ f` (`spcompLevel_sq_zero_of_failRefOn`). The squares of `spcompLevel` are
uniform in the input, so a refinement under a proper precondition gives a square of grade `0`
only on the subtype of the precondition (`spcompLevel_sq_zero_of_failRefOn_subtype`); the
failure probability under an input distribution is the graded form of `RustMFailGraded`.

## Main results

* `liftRust_eq_of_failRefOn`: on the precondition, `liftRust ∘ c` is `SPComp.pure ∘ f`.
* `spcompLevel_sq_zero_of_failRefOn`: a refinement under `True` is a square of grade `0`.
* `spcompLevel_sq_zero_of_failRefOn_subtype`: a refinement under `P` is a square of grade `0`
  on the subtype `{x // P x}`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Refinement.RustMFail

open CatCrypt.Core CatCrypt.Prob UCMonad.RustMBridge CatCrypt.Refinement.WRPGradedInstances

variable {α β : Type}

/-- On the precondition, the lift of `c` is the point mass at `f`. -/
theorem liftRust_eq_of_failRefOn {P : α → Prop} {c : α → RustM β} {f : α → β}
    (h : FailRefOn P c f) {x : α} (hx : P x) : liftRust (c x) = SPComp.pure (f x) :=
  (h x).liftRust_eq hx

/-- A refinement under `True` lifts to a square of grade `0` of `spcompLevel` with top
`SPComp.pure ∘ f` and bottom `liftRust ∘ c`. -/
theorem spcompLevel_sq_zero_of_failRefOn {c : α → RustM β} {f : α → β}
    (h : FailRefOn (fun _ => True) c f) :
    spcompLevel.Sq 0 (fun x => SPComp.pure (f x)) (fun x => liftRust (c x)) := by
  have he : (fun x => liftRust (c x)) = fun x => SPComp.pure (f x) :=
    funext fun x => liftRust_eq_of_failRefOn h trivial
  rw [he]
  exact spcompLevel.id _

/-- A refinement under `P` lifts to a square of grade `0` of `spcompLevel` on the subtype of
`P`. -/
theorem spcompLevel_sq_zero_of_failRefOn_subtype {P : α → Prop} {c : α → RustM β}
    {f : α → β} (h : FailRefOn P c f) :
    spcompLevel.Sq 0 (fun x : {x // P x} => SPComp.pure (f x.1))
      (fun x : {x // P x} => liftRust (c x.1)) :=
  spcompLevel_sq_zero_of_failRefOn (c := fun x : {x // P x} => c x.1)
    (fun x _ => h x.1 x.2)

end CatCrypt.Refinement.RustMFail
