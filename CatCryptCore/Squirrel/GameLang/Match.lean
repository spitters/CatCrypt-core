/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Match
public import CatCryptCore.Squirrel.Syntax

/-!
# First-order matching on Squirrel terms

The instance of `FOTerm` for Squirrel's terms `STm N F ℕ` with natural-number variables: a
variable is a variable, and every other constructor is a head symbol with its arguments (the
names, constants and the input have none).

## Main results

* `STmHead` — the head symbols of Squirrel terms.
* `STm.foView`, `STm.foMk`, `STm.foInst` — the view of a term, the term of a head symbol and
  arguments, and the replacement of variables.
* `instFOTermSTm` — the instance of `FOTerm`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang

variable {N : NameSig} {F : FunSig N}

/-- Head symbols of Squirrel terms: the constructors other than a variable, with the data that
are not terms. -/
inductive STmHead (N : NameSig) (F : FunSig N) where
  /-- The name `s[i]`. -/
  | name (s : N.Sym) (i : N.Idx s)
  /-- A constant datum. -/
  | cst (d : F.D)
  /-- A Boolean constant. -/
  | bool (b : Bool)
  /-- A function symbol. -/
  | fn (f : F.Fn)
  /-- A hash symbol. -/
  | hash (h : F.Hs)
  /-- Pairing. -/
  | pair
  /-- First projection. -/
  | fst
  /-- Second projection. -/
  | snd
  /-- Conditional. -/
  | ite
  /-- Equality. -/
  | eq
  /-- The input of the current action. -/
  | input

noncomputable instance : DecidableEq (STmHead N F) := Classical.decEq _

noncomputable instance : DecidableEq (STm N F ℕ) := Classical.decEq _

/-- The view of a Squirrel term: a variable, or a head symbol with its argument terms. -/
def STm.foView : STm N F ℕ → FOView (STm N F ℕ) (STmHead N F)
  | .name s i => .app (.name s i) []
  | .cst d => .app (.cst d) []
  | .bool b => .app (.bool b) []
  | .fn f t => .app (.fn f) [t]
  | .hash h t k => .app (.hash h) [t, k]
  | .pair t u => .app .pair [t, u]
  | .fst t => .app .fst [t]
  | .snd t => .app .snd [t]
  | .ite c t e => .app .ite [c, t, e]
  | .eq t u => .app .eq [t, u]
  | .input => .app .input []
  | .var x => .var x

/-- The term of a head symbol and arguments; the input at an argument list of another length. -/
def STm.foMk : STmHead N F → List (STm N F ℕ) → STm N F ℕ
  | .name s i, [] => .name s i
  | .cst d, [] => .cst d
  | .bool b, [] => .bool b
  | .fn f, [t] => .fn f t
  | .hash h, [t, k] => .hash h t k
  | .pair, [t, u] => .pair t u
  | .fst, [t] => .fst t
  | .snd, [t] => .snd t
  | .ite, [c, t, e] => .ite c t e
  | .eq, [t, u] => .eq t u
  | .input, [] => .input
  | _, _ => .input

/-- The replacement of the variables that `σ` assigns. -/
def STm.foInst (σ : ℕ → Option (STm N F ℕ)) : STm N F ℕ → STm N F ℕ :=
  STm.bind fun x => (σ x).getD (.var x)

/-- **The first-order structure of Squirrel terms.** -/
noncomputable instance instFOTermSTm : FOTerm (STm N F ℕ) where
  Head := STmHead N F
  decHead := inferInstance
  decT := inferInstance
  size := sizeOf
  view := STm.foView
  mkApp := STm.foMk
  inst := STm.foInst
  mkApp_view t h ts hv := by
    cases t <;> simp only [STm.foView, FOView.app.injEq, reduceCtorEq] at hv <;>
      (try obtain ⟨rfl, rfl⟩ := hv) <;> rfl
  inst_var σ t x hv := by
    cases t <;> simp only [STm.foView, FOView.var.injEq, reduceCtorEq] at hv <;>
      (subst hv; rfl)
  inst_app σ t h ts hv := by
    cases t <;> simp only [STm.foView, FOView.app.injEq, reduceCtorEq] at hv <;>
      obtain ⟨rfl, rfl⟩ := hv <;> rfl

end CatCrypt.Crypto.SquirrelLogic
