/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.Group
public import CatCryptCore.Examples.GroupParam

/-!
# ElectionGuard Parameters as a `GroupParam`

The election parameters `EGParams G` as the prime-order group parameters `GroupParam` of
core `Examples/GroupParam.lean`: the carrier is `G`, the scalars are the exponents `eg.Exp`,
generator exponentiation is `eg.pow`, general exponentiation is `eg.gexp`, and subtraction is
`a + (-b)`. Through this view the linear Σ-protocols of core (`linearSigma`, `dleqSigma`,
`dlogSigma`) apply to the ElectionGuard proofs of `NIZK/ChaumPedersen.lean`, `NIZK/Schnorr.lean`
and `NIZK/CDS.lean`.

## Main definitions

* `EGParams.toGroupParam` — the group parameters of `eg`.

## Main statements

* `EGParams.expNeg_expAdd` — negation distributes over addition of exponents.
* `EGParams.toGroupParam_groupExp` and the other field lemmas — the operations of
  `eg.toGroupParam` are those of `eg`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ElectionGuard

open CatCrypt.Examples
open CatCryptCore.Examples.CyclicGroupDDH (CyclicGroup)
open CatCrypt.Examples.OT.CyclicGroupRing
  (expZero_add expAdd_mul expMul_zero expZero_mul elemPow_add elemPow_zero elemPow_neg)

variable {G : Type} (eg : EGParams G)

/-- `-(a + b) = -a + -b` for exponents. -/
theorem EGParams.expNeg_expAdd (a b : eg.Exp) :
    eg.expNeg (eg.expAdd a b) = eg.expAdd (eg.expNeg a) (eg.expNeg b) := by
  apply CatCrypt.Examples.OT.CyclicGroupRing.expAdd_cancel_right (CGR := eg.toCyclicGroupRing)
    _ _ (eg.expAdd a b)
  have hA : Std.Associative eg.expAdd := ⟨eg.expAdd_assoc⟩
  have hC : Std.Commutative eg.expAdd := ⟨eg.expAdd_comm⟩
  calc eg.expAdd (eg.expNeg (eg.expAdd a b)) (eg.expAdd a b)
      = eg.expAdd (eg.expAdd a b) (eg.expNeg (eg.expAdd a b)) := eg.expAdd_comm _ _
    _ = eg.expZero := eg.expAdd_neg _
    _ = eg.expAdd (eg.expAdd a (eg.expNeg a)) (eg.expAdd b (eg.expNeg b)) := by
        rw [eg.expAdd_neg, eg.expAdd_neg, eg.expAdd_zero]
    _ = eg.expAdd (eg.expAdd (eg.expNeg a) (eg.expNeg b)) (eg.expAdd a b) := by ac_rfl

/-- The election parameters `eg` as group parameters: carrier `G`, scalars `eg.Exp`,
`exp = eg.pow`, `groupExp = eg.gexp`, `scalarSub a b = a + (-b)`, `scalarDiv = eg.expDiv`. -/
noncomputable def EGParams.toGroupParam : GroupParam where
  G := G
  Scalar := eg.Exp
  finG := eg.finG
  neG := eg.neG
  decG := Classical.decEq G
  finScalar := eg.finExp
  neScalar := eg.neExp
  decScalar := Classical.decEq eg.Exp
  generator := eg.gen
  identity := eg.one
  exp := eg.pow
  groupExp := eg.gexp
  scalarAdd := eg.expAdd
  scalarMul := eg.expMul
  scalarSub a b := eg.expAdd a (eg.expNeg b)
  scalarDiv := eg.expDiv
  scalarNeg := eg.expNeg
  scalarZero := eg.expZero
  groupMul := eg.mul
  groupInv := eg.inv
  scalarOne := eg.expOne
  exp_add := eg.pow_add
  exp_zero := eg.pow_zero
  div_mul_cancel := eg.expDiv_mul_cancel
  groupExp_generator a := by
    rw [EGParams.gexp, ← eg.pow_one, CyclicGroup.elemPow_pow (CG := eg.toCyclicGroup),
      eg.expOne_mul]
  groupExp_exp w e := CyclicGroup.elemPow_pow (CG := eg.toCyclicGroup) w e
  groupExp_one h := by
    obtain ⟨e, rfl⟩ := eg.pow_bij.2 h
    rw [EGParams.gexp, CyclicGroup.elemPow_pow (CG := eg.toCyclicGroup), eg.expMul_one]
  groupExp_add := elemPow_add (CGR := eg.toCyclicGroupRing)
  scalarSub_ne_zero _ _ h :=
    CatCrypt.Examples.OT.expSub_ne_zero_of_ne (CGR := eg.toCyclicGroupRing) h
  groupMul_identity := eg.mul_one
  identity_groupMul a := by rw [eg.mul_comm]; exact eg.mul_one a
  groupMul_inv := eg.mul_inv
  inv_groupMul a := by rw [eg.mul_comm]; exact eg.mul_inv a
  groupMul_assoc := eg.mul_assoc
  groupExp_zero := elemPow_zero (CGR := eg.toCyclicGroupRing)
  scalarMul_one := eg.expMul_one
  groupInv_groupExp h e := (elemPow_neg (CGR := eg.toCyclicGroupRing) h e).symm
  scalarSub_eq _ _ := rfl
  scalarAdd_neg := eg.expAdd_neg
  exp_surj h := eg.pow_bij.2 h
  exp_inj _ _ h := eg.pow_bij.1 h
  scalarAdd_comm := eg.expAdd_comm
  scalarAdd_assoc := eg.expAdd_assoc
  scalarMul_add := eg.expMul_add
  scalarAdd_mul := expAdd_mul (CGR := eg.toCyclicGroupRing)
  scalarMul_comm := eg.expMul_comm'
  scalarAdd_zero := eg.expAdd_zero
  scalarZero_add := expZero_add (CGR := eg.toCyclicGroupRing)
  scalarNeg_add a := by rw [eg.expAdd_comm]; exact eg.expAdd_neg a
  scalarNeg_zero := by
    have h := eg.expAdd_neg eg.expZero
    rwa [expZero_add (CGR := eg.toCyclicGroupRing)] at h
  scalarNeg_add_distrib := eg.expNeg_expAdd
  scalarMul_zero := expZero_mul (CGR := eg.toCyclicGroupRing)
  scalarZero_mul := expMul_zero (CGR := eg.toCyclicGroupRing)
  mul_div_cancel := eg.mul_div_cancel
  scalarMul_assoc := eg.expMul_assoc

/-! ## Unfolding lemmas of `EGParams.toGroupParam` -/

@[simp] theorem EGParams.toGroupParam_generator : eg.toGroupParam.generator = eg.gen := rfl

@[simp] theorem EGParams.toGroupParam_identity : eg.toGroupParam.identity = eg.one := rfl

@[simp] theorem EGParams.toGroupParam_exp : eg.toGroupParam.exp = eg.pow := rfl

@[simp] theorem EGParams.toGroupParam_groupExp : eg.toGroupParam.groupExp = eg.gexp := rfl

@[simp] theorem EGParams.toGroupParam_groupMul : eg.toGroupParam.groupMul = eg.mul := rfl

@[simp] theorem EGParams.toGroupParam_groupInv : eg.toGroupParam.groupInv = eg.inv := rfl

@[simp] theorem EGParams.toGroupParam_scalarAdd : eg.toGroupParam.scalarAdd = eg.expAdd := rfl

@[simp] theorem EGParams.toGroupParam_scalarMul : eg.toGroupParam.scalarMul = eg.expMul := rfl

@[simp] theorem EGParams.toGroupParam_scalarNeg : eg.toGroupParam.scalarNeg = eg.expNeg := rfl

@[simp] theorem EGParams.toGroupParam_scalarZero : eg.toGroupParam.scalarZero = eg.expZero := rfl

@[simp] theorem EGParams.toGroupParam_scalarDiv : eg.toGroupParam.scalarDiv = eg.expDiv := rfl

@[simp] theorem EGParams.toGroupParam_scalarSub (a b : eg.Exp) :
    eg.toGroupParam.scalarSub a b = eg.expAdd a (eg.expNeg b) := rfl

end CatCrypt.Crypto.ElectionGuard
