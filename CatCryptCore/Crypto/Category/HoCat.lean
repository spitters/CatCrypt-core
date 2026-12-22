/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The category of 1-cells of a bicategory up to invertible 2-cells

For a bicategory `B`, the category `HoCat B` has the 0-cells of `B` as objects and the
isomorphism classes of 1-cells as morphisms; composition is the horizontal composite. A
pseudofunctor induces a functor of these categories. The backdoored category `C_bd` of Farshim,
Karvonen, Knispel, Kohlweiss and Wadler (arXiv 2608.04521, Section III-A) is `HoCat` of a coPara
bicategory.

## Main definitions

* `HoCat B`: the category of 1-cells of `B` up to invertible 2-cells.
* `HoCat.homMk f`: the class of a 1-cell.
* `HoCat.map F`: the functor induced by a pseudofunctor `F`.

## Main results

* `HoCat.homMk_eq_iff`: two 1-cells have the same class iff an invertible 2-cell relates them.
* `hoCat_map_faithful`, `hoCat_map_full`, `hoCat_map_essSurj`: the induced functor is faithful,
  full or essentially surjective when the pseudofunctor is fully faithful on hom-categories,
  essentially surjective on hom-categories, or surjective on 0-cells.
* `hoCat_map_isEquivalence`: a pseudofunctor that is surjective on 0-cells and an equivalence on
  hom-categories induces an equivalence.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace CatCrypt.Category

universe w v u w' v' u'

/-- The 0-cells of a bicategory, as the objects of the category whose morphisms are 1-cells up
to invertible 2-cells. -/
structure HoCat (B : Type u) where of ::
  /-- The underlying 0-cell. -/
  as : B

section HoCat

variable {B : Type u} [Bicategory.{w, v} B]

/-- 1-cells up to invertible 2-cells form a category: composition is the horizontal composite,
and the unitors and the associator give the laws. -/
instance HoCat.category : Category.{v} (HoCat B) where
  Hom a b := Quotient (isIsomorphicSetoid (a.as ⟶ b.as))
  id a := Quotient.mk _ (𝟙 a.as)
  comp := Quotient.map₂ (fun f g => f ≫ g) (fun _ _ hf _ _ hg =>
    ⟨Bicategory.whiskerRightIso hf.some _ ≪≫ Bicategory.whiskerLeftIso _ hg.some⟩)
  id_comp := by
    rintro a b ⟨f⟩
    exact Quotient.sound ⟨Bicategory.leftUnitor f⟩
  comp_id := by
    rintro a b ⟨f⟩
    exact Quotient.sound ⟨Bicategory.rightUnitor f⟩
  assoc := by
    rintro a b c d ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound ⟨Bicategory.associator f g h⟩

/-- The class of a 1-cell. -/
def HoCat.homMk {a b : B} (f : a ⟶ b) : HoCat.of a ⟶ HoCat.of b :=
  Quotient.mk _ f

/-- Two 1-cells have the same class exactly when an invertible 2-cell relates them. -/
theorem HoCat.homMk_eq_iff {a b : B} (f g : a ⟶ b) :
    HoCat.homMk f = HoCat.homMk g ↔ Nonempty (f ≅ g) :=
  Quotient.eq

/-- Every morphism is the class of a 1-cell. -/
theorem HoCat.homMk_surjective {a b : B} (φ : HoCat.of a ⟶ HoCat.of b) :
    ∃ f : a ⟶ b, HoCat.homMk f = φ :=
  Quotient.exists_rep φ

variable {B' : Type u'} [Bicategory.{w', v'} B']

/-- A pseudofunctor induces a functor on 1-cells up to invertible 2-cells. -/
def HoCat.map (F : Pseudofunctor B B') : HoCat B ⥤ HoCat B' where
  obj a := HoCat.of (F.obj a.as)
  map := Quotient.map F.map (fun _ _ h => ⟨F.map₂Iso h.some⟩)
  map_id a := Quotient.sound ⟨F.mapId a.as⟩
  map_comp := by
    rintro a b c ⟨f⟩ ⟨g⟩
    exact Quotient.sound ⟨F.mapComp f g⟩

/-- Unfolding lemma of `HoCat.map`: the class of a 1-cell goes to the class of its image. -/
theorem HoCat.map_homMk (F : Pseudofunctor B B') {a b : B} (f : a ⟶ b) :
    (HoCat.map F).map (HoCat.homMk f) = HoCat.homMk (F.map f) :=
  rfl

variable (F : Pseudofunctor B B')

/-- The induced functor is faithful when the hom-functors are full and faithful. -/
theorem hoCat_map_faithful (hfull : ∀ a b, (F.mapFunctor a b).Full)
    (hfaith : ∀ a b, (F.mapFunctor a b).Faithful) : (HoCat.map F).Faithful where
  map_injective := by
    rintro ⟨a⟩ ⟨b⟩ ⟨f⟩ ⟨g⟩ h
    have := hfull a b
    have := hfaith a b
    exact Quotient.sound ⟨(F.mapFunctor a b).preimageIso (Quotient.exact h).some⟩

/-- The induced functor is full when the hom-functors are essentially surjective. -/
theorem hoCat_map_full (hess : ∀ a b, (F.mapFunctor a b).EssSurj) : (HoCat.map F).Full where
  map_surjective := by
    rintro ⟨a⟩ ⟨b⟩ ⟨g⟩
    have := hess a b
    exact ⟨HoCat.homMk ((F.mapFunctor a b).objPreimage g),
      Quotient.sound ⟨(F.mapFunctor a b).objObjPreimageIso g⟩⟩

/-- The induced functor is essentially surjective when the pseudofunctor is surjective on
0-cells. -/
theorem hoCat_map_essSurj (hobj : Function.Surjective F.obj) : (HoCat.map F).EssSurj where
  mem_essImage := by
    rintro ⟨Y⟩
    obtain ⟨a, rfl⟩ := hobj Y
    exact ⟨HoCat.of a, ⟨Iso.refl _⟩⟩

/-- A pseudofunctor that is surjective on 0-cells and an equivalence on hom-categories induces
an equivalence on 1-cells up to invertible 2-cells. -/
theorem hoCat_map_isEquivalence (hobj : Function.Surjective F.obj)
    (hloc : ∀ a b, (F.mapFunctor a b).IsEquivalence) : (HoCat.map F).IsEquivalence :=
  { faithful := hoCat_map_faithful F (fun a b => (hloc a b).full) (fun a b => (hloc a b).faithful)
    full := hoCat_map_full F (fun a b => (hloc a b).essSurj)
    essSurj := hoCat_map_essSurj F hobj }

end HoCat

end CatCrypt.Category
