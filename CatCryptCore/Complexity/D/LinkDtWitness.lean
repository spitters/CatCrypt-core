/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.LinkDt

/-!
# A concrete instance of `Tm.timedSim_of_costLe`

## Main results

* `Tm.timedSim_of_costLe_witness`: the literal `5` of type `nat` in the empty context, with the
  empty environments related and the costed tree `ret 5` of step cost `0` above the cost tree of
  `t.dt η`, is simulated by its evaluation at the allowance `t.allow`.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Complexity.D

open CatCrypt.Core

/-- The literal `5` in the empty context. -/
def litFiveT : Tm [] .nat := .natLit 5

/-- Instance of `Tm.timedSim_of_costLe` at `litFiveT`: the hypotheses `InDtFrag`, `FO`, the
relation of the empty environments and the cost bound are discharged. -/
theorem Tm.timedSim_of_costLe_witness :
    TimedSim (fun a w => a = w) 1 litFiveT.allow
      ((0, SPTree.Timed.ret (5 : ℕ)) : ℕ × SPTree.Timed (Val .nat))
      (litFiveT.eval Env.nil) :=
  Tm.timedSim_of_costLe litFiveT (by trivial) (by trivial)
    (η := EnvHat.nil) (ρ := Env.nil) (fun _ x => nomatch x)
    (X := ((0, SPTree.Timed.ret (5 : ℕ)) : ℕ × SPTree.Timed (Val .nat)))
    ⟨le_rfl, .ret rfl⟩

end CatCrypt.Complexity.D
