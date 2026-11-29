/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPGradedLevel

/-!
# Maps of graded levels

A map of graded levels `GradedLevel.Hom L₁ L₂` sends the objects of `L₁` to objects of `L₂`, the
programs of `L₁` to programs of `L₂` between the image objects, and the grades of `L₁` to grades of
`L₂` by a monotone map, so that a square of `L₁` of grade `g` is sent to a square of `L₂` of the
image grade. A pass whose soundness is a square of one level (an exact simulation of protocols)
gives its square at another level (a bound on the advantage of quantum adversaries) through such a
map.

## Main definitions

* `GradedLevel.Hom L₁ L₂`: a map of graded levels.
* `GradedLevel.Hom.id L`, `GradedLevel.Hom.comp`: the identity map and the composite of maps.

## Main results

* `GradedLevel.Hom.vchain`: a vertical chain of `L₁` is sent to a vertical chain of `L₂`, whose
  grade is the sum of the image grades of the hops.
* `GradedLevel.Hom.sq_vchain`: the image of the pasted square of a vertical chain, at the image of
  the sum of the grades.

## Search words

map of graded levels, functor of graded double categories, transport of squares, change of
judgement, hybrid argument, vertical chain, game hop, quantum embedding
-/

@[expose] public section

set_option autoImplicit false

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

namespace CatCrypt.Refinement.WRPGradedLevel

/-- **A map of graded levels** from `L₁` to `L₂`: a map `obj` on objects, a map `map` on
programs, and a monotone map `grade` on grades, such that a square of `L₁` of grade `g` from `x`
down to `y` is sent to a square of `L₂` of grade `grade g` from `map x` down to `map y`. -/
structure GradedLevel.Hom {Obj₁ : Type u₁} {Hom₁ : Obj₁ → Obj₁ → Type v₁} {G₁ : Type w₁}
    [AddMonoid G₁] [Preorder G₁] {Obj₂ : Type u₂} {Hom₂ : Obj₂ → Obj₂ → Type v₂} {G₂ : Type w₂}
    [AddMonoid G₂] [Preorder G₂] (L₁ : GradedLevel Hom₁ G₁) (L₂ : GradedLevel Hom₂ G₂) where
  /-- The map on objects. -/
  obj : Obj₁ → Obj₂
  /-- The map on programs. -/
  map : ∀ {a b : Obj₁}, Hom₁ a b → Hom₂ (obj a) (obj b)
  /-- The map on grades. -/
  grade : G₁ → G₂
  /-- The map on grades is monotone. -/
  grade_mono : Monotone grade
  /-- Squares are sent to squares of the image grade. -/
  sq : ∀ {a b : Obj₁} {g : G₁} {x y : Hom₁ a b}, L₁.Sq g x y → L₂.Sq (grade g) (map x) (map y)

namespace GradedLevel.Hom

variable {Obj₁ : Type u₁} {Hom₁ : Obj₁ → Obj₁ → Type v₁} {G₁ : Type w₁}
  {Obj₂ : Type u₂} {Hom₂ : Obj₂ → Obj₂ → Type v₂} {G₂ : Type w₂}
  {Obj₃ : Type u₃} {Hom₃ : Obj₃ → Obj₃ → Type v₃} {G₃ : Type w₃}
  [AddMonoid G₁] [Preorder G₁] [AddMonoid G₂] [Preorder G₂] [AddMonoid G₃] [Preorder G₃]

/-- The identity map of a graded level. -/
def id (L : GradedLevel Hom₁ G₁) : GradedLevel.Hom L L where
  obj a := a
  map x := x
  grade g := g
  grade_mono := monotone_id
  sq h := h

/-- The composite of two maps of graded levels. -/
def comp {L₁ : GradedLevel Hom₁ G₁} {L₂ : GradedLevel Hom₂ G₂} {L₃ : GradedLevel Hom₃ G₃}
    (F : GradedLevel.Hom L₁ L₂) (F' : GradedLevel.Hom L₂ L₃) : GradedLevel.Hom L₁ L₃ where
  obj a := F'.obj (F.obj a)
  map x := F'.map (F.map x)
  grade g := F'.grade (F.grade g)
  grade_mono := F'.grade_mono.comp F.grade_mono
  sq h := F'.sq (F.sq h)

/-- **Transport of a vertical chain.** Hops of `L₁` from `f i` down to `f (i + 1)` of grade
`g i`, for `i < n`, are sent to hops of `L₂`, which paste to a square of `L₂` from `map (f 0)`
down to `map (f n)` whose grade is the sum of the image grades. -/
theorem vchain {L₁ : GradedLevel Hom₁ G₁} {L₂ : GradedLevel Hom₂ G₂} (F : GradedLevel.Hom L₁ L₂)
    {a b : Obj₁} (f : ℕ → Hom₁ a b) (g : ℕ → G₁) (n : ℕ)
    (h : ∀ i < n, L₁.Sq (g i) (f i) (f (i + 1))) :
    L₂.Sq ((List.range n).map (fun i => F.grade (g i))).sum (F.map (f 0)) (F.map (f n)) :=
  L₂.vchain (fun i => F.map (f i)) (fun i => F.grade (g i)) n fun i hi => F.sq (h i hi)

/-- **The image of a pasted vertical chain**, at the image of the sum of the grades. -/
theorem sq_vchain {L₁ : GradedLevel Hom₁ G₁} {L₂ : GradedLevel Hom₂ G₂}
    (F : GradedLevel.Hom L₁ L₂) {a b : Obj₁} (f : ℕ → Hom₁ a b) (g : ℕ → G₁) (n : ℕ)
    (h : ∀ i < n, L₁.Sq (g i) (f i) (f (i + 1))) :
    L₂.Sq (F.grade ((List.range n).map g).sum) (F.map (f 0)) (F.map (f n)) :=
  F.sq (L₁.vchain f g n h)

end GradedLevel.Hom

end CatCrypt.Refinement.WRPGradedLevel
