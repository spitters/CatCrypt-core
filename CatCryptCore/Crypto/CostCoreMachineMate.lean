/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostCoreMachine
public import PolyFun.PFunctor.Cofree.Polynomial
public import PolyFun.PFunctor.Cofree.Universal
public import PolyFun.PFunctor.Dynamical.CofreeMate
public import PolyFun.PFunctor.Dynamical.Trajectory
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Skeleton: the retrofunctor of a costed system

The costed system of `CostCoreMachine` as a retrofunctor from its state comonoid into the cofree comonoid of the tree polynomial.

## Main results

* `exists_mate`: the retrofunctor whose object map is the behaviour tree (Niu and Spivak, Ch. 8).
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Container
open CatCrypt.Crypto.CostCoreMachine PFunctor

namespace CatCrypt.Crypto.CostCoreMachineMate
noncomputable section
variable {τ E O : Type}

/-- **Retrofunctor form.** The retrofunctor from the state comonoid into the
cofree comonoid whose object map is the behaviour tree (Niu and Spivak, Ch. 8: the cofree comonoid). -/
theorem exists_mate (T : Sys.Timed τ E O) :
    ∃ F : Comonoid.Hom (stateComonoid (ULift.{1} τ)) (CofreeP.comonoid (treePoly E O)),
      F.toLens.toFunA = (toDyn T).behavior := by
  exact ⟨(toDyn T).cofreeMate, DynSystem.cofreeMate_toFunA _⟩

end
end CatCrypt.Crypto.CostCoreMachineMate
