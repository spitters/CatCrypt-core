/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigOfPrims

/-!
# Tests of signatures from typed primitives

A signature of typed primitives with two types (natural numbers and Booleans) and three function
symbols (addition, the test for zero, negation). Its signature of the game language interprets a
well-typed call by the typed function and an ill-typed call by the default element.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SigOfPrimsTest

/-- Type codes of the fixture. -/
inductive ToyTy
  /-- Natural numbers, also the replication indices. -/
  | nat
  /-- Booleans. -/
  | bool
  deriving DecidableEq

/-- Carriers of the fixture. -/
def toyCar : ToyTy → Type
  | .nat => ℕ
  | .bool => Bool

instance (t : ToyTy) : DecidableEq (toyCar t) := by
  cases t <;> unfold toyCar <;> infer_instance

instance (t : ToyTy) : Inhabited (toyCar t) := by
  cases t <;> unfold toyCar <;> infer_instance

/-- Function symbols of the fixture. -/
inductive ToyFn
  /-- Addition of natural numbers. -/
  | add
  /-- The test for zero. -/
  | isZero
  /-- Negation. -/
  | not
  deriving DecidableEq

/-- Argument types of the function symbols. -/
def toyDom : ToyFn → List ToyTy
  | .add => [.nat, .nat]
  | .isZero => [.nat]
  | .not => [.bool]

/-- Result types of the function symbols. -/
def toyCod : ToyFn → ToyTy
  | .add => .nat
  | .isZero | .not => .bool

/-- Typed interpretations of the function symbols. -/
def toyFn : (f : ToyFn) → TFun toyCar (toyDom f) (toyCod f)
  | .add => fun (a b : ℕ) => a + b
  | .isZero => fun (a : ℕ) => a == 0
  | .not => fun (b : Bool) => !b

/-- The signature of typed primitives of the fixture. -/
noncomputable def toySig : PrimSig where
  Ty := ToyTy
  Car := toyCar
  dist := fun _ => PMF.pure default
  Fn := ToyFn
  dom := toyDom
  cod := toyCod
  fn := toyFn
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .nat
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- A well-typed call of addition is the sum. -/
example : toySig.toCvSig.interp ToyFn.add [⟨ToyTy.nat, (2 : ℕ)⟩, ⟨ToyTy.nat, (3 : ℕ)⟩] =
    ⟨ToyTy.nat, (5 : ℕ)⟩ := rfl

/-- A well-typed call of negation. -/
example : toySig.toCvSig.interp ToyFn.not [⟨ToyTy.bool, true⟩] = ⟨ToyTy.bool, false⟩ := rfl

/-- A call of the test for zero on an argument of the Boolean type is the default element. -/
example : toySig.toCvSig.interp ToyFn.isZero [⟨ToyTy.bool, true⟩] = ⟨ToyTy.bool, false⟩ := rfl

/-- A call of addition with one argument is the default element. -/
example : toySig.toCvSig.interp ToyFn.add [⟨ToyTy.nat, (2 : ℕ)⟩] = ⟨ToyTy.nat, (0 : ℕ)⟩ := rfl

/-- The interpretation lemma on a typed tuple. -/
example (a b : ℕ) :
    toySig.toCvSig.interp ToyFn.add (toySig.vals (toyDom .add) (a, b, ⟨⟩)) =
      ⟨ToyTy.nat, a + b⟩ :=
  toySig.toCvSig_interp ToyFn.add (a, b, ⟨⟩)

end CatCrypt.GameLang.SigOfPrimsTest
