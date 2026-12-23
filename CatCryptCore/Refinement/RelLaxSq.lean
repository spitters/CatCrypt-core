/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPRelSemantics

/-!
# Lax squares of plain relations

The relational semantics of `ThinDoubleCategory.RelSemantics` on the types of a universe in
which a horizontal arrow `α ⟶ β` is a relation `α → β → Prop` and denotes itself. Its lax
squares are the lax squares of plain relations: `LSq u f g w` says `f ; w ⊆ u ; g`, that is,
from `x` related to `y` by `f` and a step `w y y'`, the top `u` steps from `x` to some `x'`
related to `y'` by `g`. The pastings come from the thin double category
`ThinDoubleCategory.ofRelSemantics`, and the square of demonic transformers from
`WRPRelSemantics.laxSq_iff_sq`. The statements of this file mention only relations, so a
consumer never writes `Hor.of`.

## Main definitions

* `relHor`: the category on `Hor (Type u)` whose arrows are relations.
* `relTypeSem`: the relational semantics on types in which an arrow denotes itself.
* `LSq u f g w`: the lax square of relations with top `u`, left `f`, right `g`, bottom `w`.

## Main results

* `LSq.vcomp`, `LSq.hcomp`: vertical and horizontal pasting.
* `LSq.iSup`: a family of squares with common vertical sides is a square of the unions.
* `LSq.mono`: a square is antitone in its left side and monotone in its right side.
* `lsq_iff_refSq`: a lax square of relations is a square of the demonic transformers of its
  horizontal sides.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace CatCrypt.Refinement.RelLaxSq

open CategoryTheory ThinDoubleCategory CatCrypt.Refinement.WRPRelSemantics

/-- The category on `Hor (Type u)` whose arrows `α ⟶ β` are the relations `α → β → Prop`,
composed by `Relation.Comp`. -/
abbrev relHor : Category.{u} (Hor (Type u)) :=
  relCategory (C := Hor (Type u)) (fun a => Hor.as a)

/-- The relational semantics on types in which a horizontal arrow, a relation, denotes
itself. -/
def relTypeSem : @RelSemantics (Type u) id relHor :=
  letI := relHor.{u}
  { sem := fun u => u
    sem_id := fun _ => rfl
    sem_comp := fun _ _ => rfl }

/-- The lax square of relations with top `u`, left `f`, right `g` and bottom `w`: the lax
square of `relTypeSem`, `f ; w ⊆ u ; g`. -/
abbrev LSq {α β γ δ : Type u} (u : α → β → Prop) (f : α → γ → Prop) (g : β → δ → Prop)
    (w : γ → δ → Prop) : Prop :=
  letI := relHor.{u}
  RelSemantics.LaxSq (X := id) relTypeSem (a := α) (b := β) (c := γ) (d := δ) u f g w

/-- The unfolding lemma of `LSq`: a lax square of relations is a forward simulation of the
bottom by the top. -/
theorem lsq_iff {α β γ δ : Type u} (u : α → β → Prop) (f : α → γ → Prop)
    (g : β → δ → Prop) (w : γ → δ → Prop) :
    LSq u f g w ↔ ∀ x y y', f x y → w y y' → ∃ x', u x x' ∧ g x' y' :=
  Iff.rfl

/-- Vertical pasting: the bottom of the first square is the top of the second. -/
theorem LSq.vcomp {α β γ δ γ' δ' : Type u} {u : α → β → Prop} {f : α → γ → Prop}
    {g : β → δ → Prop} {w : γ → δ → Prop} {f' : γ → γ' → Prop} {g' : δ → δ' → Prop}
    {z : γ' → δ' → Prop} (s : LSq u f g w) (t : LSq w f' g' z) :
    LSq u (Relation.Comp f f') (Relation.Comp g g') z :=
  letI := relHor.{u}
  (ofRelSemantics (X := id) relTypeSem).vcomp (a := α) (b := β) (c := γ) (d := δ)
    (c' := γ') (d' := δ') (u := u) (w := w) (z := z) s t

/-- Horizontal pasting: the right side of the first square is the left side of the
second. -/
theorem LSq.hcomp {α β β' γ δ δ' : Type u} {u : α → β → Prop} {f : α → γ → Prop}
    {g : β → δ → Prop} {w : γ → δ → Prop} {u' : β → β' → Prop} {k : β' → δ' → Prop}
    {w' : δ → δ' → Prop} (s : LSq u f g w) (t : LSq u' g k w') :
    LSq (Relation.Comp u u') f k (Relation.Comp w w') :=
  letI := relHor.{u}
  (ofRelSemantics (X := id) relTypeSem).hcomp (a := α) (b := β) (b' := β') (c := γ) (d := δ)
    (d' := δ') (u := u) (w := w) (u' := u') (w' := w') s t

/-- A family of squares with common vertical sides is a square of the unions of the tops and
of the bottoms. -/
theorem LSq.iSup {ι : Sort*} {α β γ δ : Type u} {u : ι → α → β → Prop} {f : α → γ → Prop}
    {g : β → δ → Prop} {w : ι → γ → δ → Prop} (s : ∀ i, LSq (u i) f g (w i)) :
    LSq (fun x x' => ∃ i, u i x x') f g (fun y y' => ∃ i, w i y y') := by
  simp only [lsq_iff] at *
  grind

/-- A square is antitone in its left side and monotone in its right side. -/
theorem LSq.mono {α β γ δ : Type u} {u : α → β → Prop} {f f₀ : α → γ → Prop}
    {g g₀ : β → δ → Prop} {w : γ → δ → Prop} (s : LSq u f g w)
    (hf : ∀ x y, f₀ x y → f x y) (hg : ∀ x y, g x y → g₀ x y) : LSq u f₀ g₀ w := by
  simp only [lsq_iff] at *
  grind

/-- A lax square of relations is a square of the demonic transformers of its horizontal
sides between the vertical arrows of its vertical sides. -/
theorem lsq_iff_refSq {α β γ δ : Type u} (u : α → β → Prop) (f : α → γ → Prop)
    (g : β → δ → Prop) (w : γ → δ → Prop) :
    LSq u f g w ↔
      WRPTransformers.Sq (.mk (boxTrans u)) (relVHom f) (relVHom g) (.mk (boxTrans w)) :=
  letI := relHor.{u}
  laxSq_iff_sq (X := id) relTypeSem (a := α) (b := β) (c := γ) (d := δ) u f g w

end CatCrypt.Refinement.RelLaxSq
