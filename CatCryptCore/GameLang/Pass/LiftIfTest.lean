/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.LiftIf
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of `liftIf`

A signature with one function symbol, a conditional on Booleans, and a game whose oracle assigns
`ifF(b, t₁, t₂)`: `liftIf` turns the assignment into an `if` on `b`, and refuses a path at which
no assignment holds the symbol.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.LiftIfTest

open CatCrypt.GameLang.SyntaxTest

/-- Type codes of the fixture: Booleans and indices. -/
inductive ITy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the fixture. -/
def iCar : ITy → Type
  | .bool => Bool
  | .idx => ℕ

instance (t : ITy) : DecidableEq (iCar t) := by
  cases t <;> unfold iCar <;> infer_instance

instance (t : ITy) : Inhabited (iCar t) := by
  cases t <;> unfold iCar <;> infer_instance

/-- The interpretation of the single symbol of the fixture, a conditional. -/
def iInterp (args : List ((t : ITy) × iCar t)) : (t : ITy) × iCar t :=
  match args with
  | [v, v₁, v₂] => if v = ⟨.bool, (true : Bool)⟩ then v₁ else v₂
  | _ => ⟨.bool, (false : Bool)⟩

/-- A signature with one function symbol, a conditional on Booleans. -/
noncomputable def iSig : CvSig where
  Ty := ITy
  Car := iCar
  dist := fun _ => PMF.pure default
  Fn := Unit
  dom := fun _ => [.bool, .bool, .bool]
  cod := fun _ => .bool
  interp := fun _ => iInterp
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Unit
  TblName := Empty
  tblTy := Empty.elim

/-- The conditional of the fixture. -/
noncomputable def iIf : IfSym iSig where
  fn := ()
  interp_ite := fun _ _ _ => rfl

/-- A game whose oracle returns `ifF(b, t₁, t₂)` through an assignment. -/
noncomputable def iGame : Game iSig fdhIface where
  init := []
  cells := []
  oracles := .decl FdhOrcName.test [(1, ITy.bool), (2, ITy.bool), (3, ITy.bool)]
    (.assign 0 (.app () [.var 1 [], .var 2 [], .var 3 []]) (.ret [.var 0 []] 0))
  sites := []

/-- The game with the conditional lifted. -/
noncomputable def iGame' : Game iSig fdhIface where
  init := []
  cells := []
  oracles := .decl FdhOrcName.test [(1, ITy.bool), (2, ITy.bool), (3, ITy.bool)]
    (.ite (.var 1 []) (.assign 0 (.var 2 []) (.ret [.var 0 []] 0))
      (.assign 0 (.var 3 []) (.ret [.var 0 []] 0)))
  sites := []

/-- `liftIf` at the assignment lifts the conditional. -/
example : liftIf iIf [] iGame = some iGame' := by decide

/-- `liftIf` refuses a path at which no assignment holds the symbol. -/
example : liftIf iIf [0] iGame = none := by decide

end CatCrypt.GameLang.LiftIfTest
