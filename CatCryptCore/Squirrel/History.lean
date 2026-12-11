/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Syntax

/-!
# Histories and term utilities of Squirrel protocols

The entries of a history of a protocol of `CatCryptCore.Squirrel.Syntax` and the finite
connectives and variable operations on its terms.

## Main results

* `Entry`, `Hist`, `SqMsg`, `SqHist` — history entries (an executed instance, its input, the
  value of `exec` after it and its output) and histories, newest entry first.
* `STm.anyOf`, `STm.conj` — finite disjunctions and conjunctions of terms
  (`STm.isTrue_eval_anyOf`, `STm.isTrue_eval_conj`).
* `STm.lift`, `STm.close`, `STm.noVar` — a term without variables as a term over any variables,
  the term with every variable replaced by the constant `false`, and the terms that read no
  variable; `STm.close_lift`, and `STm.eval_close` for terms that read no variable.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

/-! ## Histories -/

/-- An entry of the history: an executed action instance, its input, the value of the `exec`
macro after it and its output. -/
structure Entry (A : ActSig) (M : Type) where
  /-- The action. -/
  act : A.Act
  /-- Its index. -/
  ix : A.Ix act
  /-- The input. -/
  inp : M
  /-- The value of `exec` after the action. -/
  exec : Bool
  /-- The output. -/
  out : M

/-- A history, the newest entry first. -/
abbrev Hist (A : ActSig) (M : Type) := List (Entry A M)

variable {N : NameSig}

/-- Messages of the protocols over `F`. -/
abbrev SqMsg (F : FunSig N) := Msg N F.D

/-- Histories of the protocols over `F` and `A`. -/
abbrev SqHist (F : FunSig N) (A : ActSig) := Hist A (SqMsg F)

variable {F : FunSig N}

/-! ## Terms -/

namespace STm

variable {V W : Type}

/-- The finite disjunction of the Boolean terms `c a` over the list `L`: `if c a₁ then true else
if c a₂ then true else … false`. -/
def anyOf {α : Type} (L : List α) (c : α → STm N F W) : STm N F W :=
  L.foldr (fun a d => .ite (c a) (.bool true) d) (.bool false)

/-- The finite disjunction holds when one of its terms holds. -/
theorem isTrue_eval_anyOf {α : Type} (L : List α) (c : α → STm N F W) (ν : NameVal N)
    (inp : SqMsg F) (ρ : W → SqMsg F) :
    ((STm.anyOf L c).eval ν inp ρ).isTrue = L.any fun a => ((c a).eval ν inp ρ).isTrue := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons, STm.eval, List.any_cons] at ih ⊢
    split <;> simp_all [Msg.isTrue]

/-- The conjunction of a list of Boolean terms: `true` for the empty list, the term itself for
one term, and `if c then (conj cs) else false` otherwise. -/
def conj : List (STm N F W) → STm N F W
  | [] => .bool true
  | [c] => c
  | c :: d :: cs => .ite c (conj (d :: cs)) (.bool false)

/-- The conjunction holds when each of its terms holds. -/
theorem isTrue_eval_conj (L : List (STm N F W)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : W → SqMsg F) :
    ((conj L).eval ν inp ρ).isTrue = L.all fun c => (c.eval ν inp ρ).isTrue := by
  induction L using conj.induct with
  | case1 => rfl
  | case2 c => simp [conj]
  | case3 c d cs ih =>
    simp only [conj, eval, List.all_cons] at ih ⊢
    split <;> simp_all [Msg.isTrue]

/-- A term without variables as a term over the variables `V`. -/
def lift (t : STm N F Empty) : STm N F V := t.bind Empty.elim

/-- The term with every variable replaced by the constant `false`. -/
def close (t : STm N F V) : STm N F Empty := t.bind fun _ => .bool false

/-- Whether a term reads no variable. -/
def noVar : STm N F V → Bool
  | name _ _ => true
  | cst _ => true
  | bool _ => true
  | fn _ t => t.noVar
  | hash _ t k => t.noVar && k.noVar
  | pair t u => t.noVar && u.noVar
  | fst t => t.noVar
  | snd t => t.noVar
  | ite c t e => c.noVar && t.noVar && e.noVar
  | eq t u => t.noVar && u.noVar
  | input => true
  | var _ => false

/-- Closing a lifted term gives the term back. -/
@[simp] theorem close_lift (t : STm N F Empty) : (t.lift : STm N F V).close = t := by
  induction t with
  | var x => exact x.elim
  | _ => simp_all [lift, close, bind]

/-- A lifted term reads no variable. -/
@[simp] theorem noVar_lift (t : STm N F Empty) : (t.lift : STm N F V).noVar = true := by
  induction t with
  | var x => exact x.elim
  | _ => simp_all [lift, bind, noVar]

/-- A term that reads no variable evaluates independently of the valuation of the variables. -/
theorem eval_noVar {t : STm N F V} (ht : t.noVar = true) (ν : NameVal N) (inp : SqMsg F)
    (ρ ρ' : V → SqMsg F) : t.eval ν inp ρ = t.eval ν inp ρ' := by
  induction t <;> simp_all [noVar, eval]

/-- A term that reads no variable evaluates as its closed form. -/
theorem eval_close {t : STm N F V} (ht : t.noVar = true) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) : t.close.eval ν inp Empty.elim = t.eval ν inp ρ := by
  rw [close, eval_bind]
  exact eval_noVar ht ν inp _ ρ

end STm

end CatCrypt.Crypto.SquirrelLogic
