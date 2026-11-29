/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# Resampling and translating a uniform value inside a bind

## Main results

* `CatCrypt.Crypto.SquirrelLogic.bind_uniform_update` — resampling one coordinate of a uniform
  function inside a bind.
* `CatCrypt.Crypto.SquirrelLogic.bind_uniform_add` — translating a uniform group element by a
  constant inside a bind.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto

/-- Resampling the coordinate `d` of a uniform function inside a bind. -/
theorem bind_uniform_update {D E β : Type} [Fintype D] [DecidableEq D] [Fintype E] [Nonempty E]
    (d : D) (g : (D → E) → PMF β) :
    (PMF.uniformFintype (D → E)).bind g = (PMF.uniformFintype (D → E)).bind fun f =>
      (PMF.uniformFintype E).bind fun e => g (Function.update f d e) := by
  conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update d]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Translating a uniform group element by `x` inside a bind. -/
theorem bind_uniform_add {X : Type} [Fintype X] [Nonempty X] [AddGroup X] (x : X) {β : Type}
    (f : X → PMF β) :
    (PMF.uniformFintype X).bind (fun a => f (x + a)) = (PMF.uniformFintype X).bind f := by
  conv_rhs => rw [← PMF.uniformFintype_map_equiv (Equiv.addLeft x)]
  simp only [PMF.bind_map, Function.comp_def, Equiv.coe_addLeft]

end CatCrypt.Crypto.SquirrelLogic
