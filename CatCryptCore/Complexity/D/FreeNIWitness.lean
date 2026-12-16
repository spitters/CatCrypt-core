/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.FreeNI
public import CatCryptCore.Complexity.D.RespB

/-!
# A concrete instance of `Tm.free_noninterference`

## Main results

* `Tm.free_noninterference_witness`: the term that returns the public literal `0` in front of the
  empty public context and a secret bit, under the relation of the secret type `bool`: its cost
  does not depend on the secret bit, and its result is the same tree for both secrets.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Complexity.D

/-- A term with one secret bit in front of the empty context, returning the literal `0`. -/
def secretBitT : Tm [.base .bool] .nat := .natLit 0

/-- The relation of the secret types with the secret type `bool`. -/
abbrev boolSecret : FTy → Prop := fun s => s = .bool

/-- Instance of `Tm.free_noninterference` at the term `secretBitT` with `bool` the only secret
type: every hypothesis is discharged, and the conclusion holds for any two secret bits. -/
theorem Tm.free_noninterference_witness (k k' : Bool) :
    (secretBitT.eval (Env.nil.cons (τ := .base .bool) k)).cost =
        (secretBitT.eval (Env.nil.cons (τ := .base .bool) k')).cost ∧
      (Ty.nat.Pub boolSecret →
        secretBitT.eval (Env.nil.cons (τ := .base .bool) k) =
          secretBitT.eval (Env.nil.cons (τ := .base .bool) k')) :=
  Tm.free_noninterference (Sec := boolSecret) (s := .bool) rfl secretBitT
    (by unfold secretBitT; resp_b) (by simp) Env.nil k k'

end CatCrypt.Complexity.D
