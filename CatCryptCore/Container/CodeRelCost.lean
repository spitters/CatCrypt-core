/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Container.CodeCost
public import PolyFun.PFunctor.Free.CodeRel

/-!
# Costs of related programs

A signature relation `S` between containers `A` and `B` relates positions and, over related
positions, directions; `HFreeRel S R` is its lift to programs of the free monads. This module
gives the converse of a signature relation and of the lift, and bounds the cost of a program by
the cost of a related program: when every direction of the right program has a related direction
of the left program and related positions have charges `χ' ≤ χ`, the right program costs at most
the left one (`HFreeRel.cost_le`); when directions are related totally on both sides and charges
agree, related programs cost the same (`HFreeRel.cost_eq`). These generalise `FreeRel.cost_eq`
from one container to two.

## Main definitions

* `SigRel.flip`: the converse of a signature relation.

## Main results

* `HFreeRel.flip`: the lift of the converse relation relates the programs in the other order.
* `HFreeRel.cost_le`, `HFreeRel.cost_eq`: related charges give bounded and equal costs.

## Search words

cost, charge, signature relation, heterogeneous lift, free monad, container, converse
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace CatCrypt.Container

open PFunctor

variable {A B : PFunctor.{u, v}} {X Y : Type w}

/-- The converse of a signature relation. -/
def _root_.PFunctor.SigRel.flip (S : SigRel A B) : SigRel B A where
  pos := fun b a => S.pos a b
  dir := fun b a d' d => S.dir a b d d'

/-- The heterogeneous lift of the converse relation along the converse signature relation relates
`y` to `x` when the lift relates `x` to `y`. -/
theorem _root_.PFunctor.HFreeRel.flip {S : SigRel A B} {R : X → Y → Prop} {x : A.FreeM X}
    {y : B.FreeM Y} (h : HFreeRel S R x y) : HFreeRel S.flip (fun b a => R a b) y x := by
  induction h with
  | pure hab => exact .pure hab
  | liftBind hpos _ ih => exact .liftBind hpos fun d' d hd => ih d d' hd

/-- **Related charges bound costs.** When every direction of the right program has a related
direction of the left program, and related positions have charges in the order `χ' ≤ χ`, the cost
of the right program is at most the cost of the left program. -/
theorem _root_.PFunctor.HFreeRel.cost_le {S : SigRel A B} {R : X → Y → Prop} {χ : A.A → ℕ}
    {χ' : B.A → ℕ} (hχ : ∀ a b, S.pos a b → χ' b ≤ χ a)
    (ht : ∀ a b, S.pos a b → ∀ d', ∃ d, S.dir a b d d')
    {x : A.FreeM X} {y : B.FreeM Y} (h : HFreeRel S R x y) : cost χ' y ≤ cost χ x := by
  induction h with
  | pure _ => exact le_of_eq rfl
  | @liftBind a b k k' hp _ ih =>
    rw [cost_liftBind, cost_liftBind]
    refine add_le_add (by exact_mod_cast hχ _ _ hp) (iSup_le fun d' => ?_)
    obtain ⟨d, hd⟩ := ht _ _ hp d'
    exact (ih d d' hd).trans (le_iSup (fun d => cost χ (k d)) d)

/-- **Related charges give equal costs.** When the relation on directions is total on both sides
at related positions, and related positions have equal charges, related programs have equal
costs. -/
theorem _root_.PFunctor.HFreeRel.cost_eq {S : SigRel A B} {R : X → Y → Prop} {χ : A.A → ℕ}
    {χ' : B.A → ℕ} (hχ : ∀ a b, S.pos a b → χ a = χ' b)
    (hl : ∀ a b, S.pos a b → ∀ d, ∃ d', S.dir a b d d')
    (hr : ∀ a b, S.pos a b → ∀ d', ∃ d, S.dir a b d d') {x : A.FreeM X} {y : B.FreeM Y}
    (h : HFreeRel S R x y) : cost χ x = cost χ' y :=
  le_antisymm
    (HFreeRel.cost_le (S := S.flip) (fun b a hp => (hχ a b hp).le) (fun b a hp d => hl a b hp d)
      h.flip)
    (HFreeRel.cost_le (fun a b hp => (hχ a b hp).ge) hr h)

end CatCrypt.Container
