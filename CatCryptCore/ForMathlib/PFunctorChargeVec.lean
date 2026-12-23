/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.PFunctorChargeUnder
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vector charges, prices and simulation under allowed answers

A charge `c : P.A → ι → R` with values in the pointwise lattice `ι → R` counts one resource per
index `i`. PolyFun proves that the component `i` of the charge fold is the scalar charge fold at
`fun a => c a i` (`PFunctor.FreeM.wpFold_chargeUnder_pi_apply`, `wpFold_chargeUnder_pi_le_iff`) and
that pricing the components turns a vector bound into a scalar bound
(`wpFold_chargeUnder_price_le`, `wpFold_chargeUnder_price_le_sum`).

A program simulated through a handler whose allowed returns at `a` satisfy `allowsP a` costs, under
the answers allowed by `allows`, at most the program read under `allowsP` with each call at `a`
charged the handler's worst-case cost at `a`.

## Main results

* `PFunctor.FreeM.wpFold_chargeUnder_liftM_le` — simulation overhead under allowed answers
-/

@[expose] public section

set_option autoImplicit false

universe uA uB uA₂ v w

open scoped BigOperators

namespace PFunctor

namespace FreeM

variable {P : PFunctor.{uA, uB}}

section Vector

variable {α : Type v}

end Vector

section Simulation

variable {α : Type uB}

/-- **Simulation overhead under allowed answers.** If every return of the handler at `a` allowed
by `allows` satisfies `allowsP a`, a program simulated through the handler costs, under
`allows`, at most the program read under `allowsP` with each call at `a` charged the handler's
worst-case cost at `a` under `allows`. -/
theorem wpFold_chargeUnder_liftM_le {Q : PFunctor.{uA₂, uB}} (c : Q.A → ℕ∞)
    (allows : (a : Q.A) → Q.B a → Prop) (allowsP : (a : P.A) → P.B a → Prop)
    (handler : (a : P.A) → FreeM Q (P.B a))
    (hhandler : ∀ a, wpFold (OpSpec.demonicUnder allows) (handler a) (allowsP a))
    (x : FreeM P α) :
    wpFold (OpSpec.chargeUnder c allows) (x.liftM handler) (fun _ => 0) ≤
      wpFold (OpSpec.chargeUnder
        (fun a => wpFold (OpSpec.chargeUnder c allows) (handler a) fun _ => 0) allowsP)
        x (fun _ => 0) :=
  costUnder_liftM_le c handler hhandler x

end Simulation

end FreeM

end PFunctor
