/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPRelLift
public import Transfer.Base.Related
public import Transfer.Combinators.ParamArrow
public import Transfer.Congruence.ParamAuto
public import RefinementWP.Leaf

/-!
# Parametricity relations as refinements of pure programs

A relation of ParamTransfer between a concrete type and an abstract type is a vertical arrow of
the refinement squares at the level of pure programs: related values give a refinement of `pure`
by `pure` under `⊤` at the return relation of the relation, and functions related by Trocq's
arrow relation `R_arrow` map a refinement at the relation of their domains to a refinement at the
relation of their codomains.

A registered realization of an operation (`Transfer.RelatedBinOp enc op bop`, the square
`enc (op x y) = bop (enc x) (enc y)`) is registered once. This module reads it as a registered
refinement of calls (`RefinementWP.RefinesCall`) of `pure (bop x y)` against `pure (op a b)`, with
the condition that the concrete arguments encode the abstract ones, so that `wrp_step` uses it
at a sequencing step. The `@[param]` witness of the same square is
`Transfer.Param.paramWitnessOfRelatedBinOp`. The concrete program is the first argument, as in
`Refines`, so the return relation is the encoding relation read from the concrete side
(`encRelC`).

## Main definitions

* `encRelC enc`: the relation `fun c a => enc a = c` of a concrete value and an abstract value.

## Main results

* `refines_pure_param`: values related by a `Param` relation give a refinement of pure programs.
* `refines_map_of_R_arrow`: functions related by `R_arrow` carry refinements through `map`.
* `refinesCall_binOp`, `refinesCall_unOp`: registered realizations as registered refinements.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPParam

open RefinementWP Lean.Order Std.WP CatCrypt.Refinement.WRPRelLift

/-- The encoding relation read from the concrete side: the concrete value `c` is the encoding of
the abstract value `a`. -/
abbrev encRelC {A α : Type*} (enc : A → α) : α → A → Prop := fun c a => enc a = c

universe u v w w'

variable {mc ma : Type v → Type u} [Monad mc] [Monad ma] {CPred APred : Type w}
  {CE AE : Type w'} [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE] [Heyting CPred] [WPMonadExact ma]

/-- Values related by a parametricity relation give a refinement of the pure programs at the
return relation of that relation. -/
theorem refines_pure_param {m n : Transfer.Param.MapClass} {C A : Type v}
    (P : Transfer.Param.Param m n C A) (γ : Concretization CPred APred) (eps : AE → CE)
    {c : C} {a : A} (h : P.R c a) :
    Refines top γ eps (pure c : mc C) (pure a : ma A)
      (fun x y => CompleteLattice.ofProp (P.R x y)) :=
  refines_pure_pure γ eps h

/-- Functions related by Trocq's arrow relation carry a refinement at the relation of their
domains to a refinement of the mapped programs at the relation of their codomains. -/
theorem refines_map_of_R_arrow {mA nA mB nB : Transfer.Param.MapClass} {C A D B : Type v}
    (PA : Transfer.Param.Param mA nA C A) (PB : Transfer.Param.Param mB nB D B)
    (γ : Concretization CPred APred) (eps : AE → CE) {f : C → D} {g : A → B}
    (hf : Transfer.Param.R_arrow PA PB f g) {c : mc C} {a : ma A}
    (h : Refines top γ eps c a (fun x y => CompleteLattice.ofProp (PA.R x y))) :
    Refines top γ eps (f <$> c) (g <$> a) (fun x y => CompleteLattice.ofProp (PB.R x y)) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact (Refines.relLift γ eps).rel_bind h fun _ _ hxy => (Refines.relLift γ eps).rel_pure (hf hxy)

/-- A registered realization of a binary operation gives the refinement of `pure (op a b)` by
`pure (bop x y)` at the encoding relation when the concrete arguments encode the abstract ones. -/
theorem refines_pure_binOp {A α : Type v} (enc : A → α) {op : A → A → A} {bop : α → α → α}
    [h : Transfer.RelatedBinOp enc op bop] (γ : Concretization CPred APred) (eps : AE → CE)
    {x y : α} {a b : A} (ha : enc a = x) (hb : enc b = y) :
    Refines top γ eps (pure (bop x y) : mc α) (pure (op a b) : ma A)
      (fun c v => CompleteLattice.ofProp (encRelC enc c v)) :=
  refines_pure_pure γ eps (R := encRelC enc) (by simp [encRelC, h.comm, ha, hb])

/-- A registered realization of a unary operation gives the refinement of `pure (op a)` by
`pure (uop x)` at the encoding relation when the concrete argument encodes the abstract one. -/
theorem refines_pure_unOp {A α : Type v} (enc : A → α) {op : A → A} {uop : α → α}
    [h : Transfer.RelatedUnOp enc op uop] (γ : Concretization CPred APred) (eps : AE → CE)
    {x : α} {a : A} (ha : enc a = x) :
    Refines top γ eps (pure (uop x) : mc α) (pure (op a) : ma A)
      (fun c v => CompleteLattice.ofProp (encRelC enc c v)) :=
  refines_pure_pure γ eps (R := encRelC enc) (by simp [encRelC, h.comm, ha])

/-- A registered realization of a binary operation is a registered refinement of the call
`pure (op a b)` by the call `pure (bop (enc a) (enc b))`. After `wrp_step` has substituted the
hypotheses `enc a = x` of the encoding relation, the concrete arguments have this form, and the
encoding is read off them. -/
instance refinesCall_binOp {A α : Type v} {enc : A → α} {op : A → A → A} {bop : α → α → α}
    [Transfer.RelatedBinOp enc op bop] {γ : Concretization CPred APred} {eps : AE → CE}
    {a b : A} :
    RefinesCall (pure (bop (enc a) (enc b)) : mc α) (pure (op a b) : ma A) γ eps True
      (fun c v => CompleteLattice.ofProp (encRelC enc c v)) where
  refines _ := refines_pure_binOp enc γ eps rfl rfl

/-- A registered realization of a unary operation is a registered refinement of the call
`pure (op a)` by the call `pure (uop (enc a))`. -/
instance refinesCall_unOp {A α : Type v} {enc : A → α} {op : A → A} {uop : α → α}
    [Transfer.RelatedUnOp enc op uop] {γ : Concretization CPred APred} {eps : AE → CE} {a : A} :
    RefinesCall (pure (uop (enc a)) : mc α) (pure (op a) : ma A) γ eps True
      (fun c v => CompleteLattice.ofProp (encRelC enc c v)) where
  refines _ := refines_pure_unOp enc γ eps rfl

end CatCrypt.Refinement.WRPParam

/-- The arm of `wrp_leaf` at a refinement of pure programs `Refines ⊤ γ eps (pure x) (pure y)`
at a return relation `ofProp ∘ R` over an exact abstract monad: the goal is reduced to `R x y` by
`refines_pure_pure`, which `param_auto` closes. The match is at reducible transparency, so the arm
fails at once on programs that only unfold to `pure`. -/
macro_rules
  | `(tactic| wrp_leaf) =>
    `(tactic| ((with_reducible refine CatCrypt.Refinement.WRPRelLift.refines_pure_pure _ _ ?_)
      <;> param_auto))

namespace CatCrypt.Refinement.WRPParam.Example

open RefinementWP Lean.Order Std.WP CatCrypt.Refinement.WRPParam

variable {mc ma : Type → Type} [Monad mc] [Monad ma] {CPred APred CE AE : Type}
  [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE] [Heyting CPred] [WPMonadExact ma]

/-- A registered realization is used by `wrp_steps` after a sequencing step at the encoding
relation. -/
example (γ : Concretization CPred APred) (eps : AE → CE) (c : mc Int) (a : ma Nat) (b : Nat)
    [Transfer.RelatedBinOp Int.ofNat (· + ·) (· + ·)]
    (h : Refines top γ eps c a (fun x y => CompleteLattice.ofProp (encRelC Int.ofNat x y))) :
    Refines top γ eps (c >>= fun x => pure (x + Int.ofNat b)) (a >>= fun y => pure (y + b))
      (fun x y => CompleteLattice.ofProp (encRelC Int.ofNat x y)) := by
  wrp_step using (fun x y => CompleteLattice.ofProp (encRelC Int.ofNat x y))
  · exact h
  · wrp_steps

/-- The `param_auto` arm of `wrp_leaf` closes a refinement of pure programs whose relation is a
cast equation. -/
example (γ : Concretization CPred APred) (eps : AE → CE) (a b : Nat) :
    Refines top γ eps (pure ((a : Int) + b) : mc Int) (pure (a + b) : ma Nat)
      (fun x y => CompleteLattice.ofProp (encRelC Int.ofNat x y)) := by
  wrp_leaf

end CatCrypt.Refinement.WRPParam.Example
