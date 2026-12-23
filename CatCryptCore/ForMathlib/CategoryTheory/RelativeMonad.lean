/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.FintypeCat

/-!
# Relative monads

A monad relative to a functor `J : D ⥤ C` (Altenkirch, Chapman, Uustalu, *Monads need not be
endofunctors*, LMCS 2015) is given in extension form: an object map `D → C`, a unit
`J X ⟶ T X` and an extension `(J X ⟶ T Y) → (T X ⟶ T Y)` that satisfy the three laws of a Kleisli
triple. The category of Kleisli morphisms `J X ⟶ T Y` has the objects of `D`.

## Main definitions

* `RelativeMonad J`: a monad relative to `J`.
* `RelativeMonad.toFunctor`: the functor underlying a relative monad.
* `RelativeMonad.Kleisli`: the Kleisli category, with `toKleisli` (the identity on objects),
  `fromKleisli` and the hom-set bijection `homEquiv` of the relative adjunction.
* `RelativeMonad.precomp`: precomposition with a functor.
* `Monad.restrict`: the restriction of a monad along a functor.
* `Monad.toRelativeMonad`, `RelativeMonad.toMonad`: monads are the relative monads along
  the identity functor, with the round trips and the comparison `Monad.kleisliToRelative` of the
  Kleisli categories.
* `finRelativeMonad`: the relative monad on finite types of a monad on types.
* `Functor.yonedaRelativeMonad`: a functor `J : C ⥤ K` gives a relative monad along the Yoneda
  embedding of `C`, whose Kleisli category receives `C` and maps to `K`.
-/

set_option autoImplicit false

@[expose] public section

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

namespace CategoryTheory

open Category

/-! ## Relative monads -/

section Relative

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]

/-- A monad relative to the functor J (ACU 2015): an object map, a unit and an
extension operation, with the three laws of a Kleisli triple. -/
structure RelativeMonad (J : D ⥤ C) where
  /-- The object map. -/
  obj : D → C
  /-- The unit. -/
  unit (X : D) : J.obj X ⟶ obj X
  /-- The Kleisli extension. -/
  extend {X Y : D} (f : J.obj X ⟶ obj Y) : obj X ⟶ obj Y
  extend_unit (X : D) : extend (unit X) = 𝟙 (obj X)
  unit_extend {X Y : D} (f : J.obj X ⟶ obj Y) : unit X ≫ extend f = f
  extend_comp {X Y Z : D} (f : J.obj X ⟶ obj Y) (g : J.obj Y ⟶ obj Z) :
    extend (f ≫ extend g) = extend f ≫ extend g

namespace RelativeMonad

attribute [simp] extend_unit extend_comp
attribute [reassoc (attr := simp)] unit_extend

variable {J : D ⥤ C} (T : RelativeMonad J)

/-- The functor underlying a relative monad (ACU 2015). -/
@[simps]
def toFunctor : D ⥤ C where
  obj := T.obj
  map f := T.extend (J.map f ≫ T.unit _)
  map_id X := by simp
  map_comp f g := by simp [← extend_comp]

/-- The objects of the Kleisli category of a relative monad: those of the source of J. -/
structure Kleisli (T : RelativeMonad J) where mk (T) ::
  /-- The underlying object of the source category. -/
  of : D

namespace Kleisli

variable {T}

/-- A Kleisli morphism from X to Y is a morphism from J X to T Y. -/
structure Hom (X Y : Kleisli T) where
  /-- The underlying morphism of the target category. -/
  of : J.obj X.of ⟶ T.obj Y.of

attribute [local ext] Hom

/-- The Kleisli category of a relative monad (ACU 2015). -/
instance category : Category (Kleisli T) where
  Hom := Hom
  id X := ⟨T.unit X.of⟩
  comp f g := ⟨f.of ≫ T.extend g.of⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[ext]
lemma hom_ext {X Y : Kleisli T} {f g : X ⟶ Y} (h : f.of = g.of) : f = g := Hom.ext h

/-- Unfolding lemma of the identity of the Kleisli category. -/
@[simp] lemma id_of (X : Kleisli T) : Hom.of (𝟙 X) = T.unit X.of := rfl

/-- Unfolding lemma of the composition of the Kleisli category. -/
@[simp] lemma comp_of {X Y Z : Kleisli T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = f.of ≫ T.extend g.of := rfl

variable (T)

/-- The functor from the source category to the Kleisli category; it is the identity on
objects. -/
@[simps]
def toKleisli : D ⥤ Kleisli T where
  obj X := .mk T X
  map f := ⟨J.map f ≫ T.unit _⟩
  map_id X := by ext; simp
  map_comp f g := by ext; simp

/-- The functor from the Kleisli category to the target category. -/
@[simps]
def fromKleisli : Kleisli T ⥤ C where
  obj X := T.obj X.of
  map f := T.extend f.of
  map_id X := by simp
  map_comp f g := by simp

/-- The relative adjunction between toKleisli and fromKleisli along J, as a bijection of
hom-sets (ACU 2015). -/
def homEquiv (X : D) (Y : Kleisli T) :
    ((toKleisli T).obj X ⟶ Y) ≃ (J.obj X ⟶ (fromKleisli T).obj Y) where
  toFun f := f.of
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toKleisli_obj_bijective : Function.Bijective (toKleisli T).obj :=
  ⟨fun _ _ h => congrArg Kleisli.of h, fun X => ⟨X.of, rfl⟩⟩

/-- toKleisli followed by fromKleisli is the underlying functor. -/
def toKleisliCompFromKleisli : toKleisli T ⋙ fromKleisli T ≅ T.toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by intro X Y f; exact (Category.comp_id _).trans (Category.id_comp _).symm)

end Kleisli

/-- Precomposition of a relative monad with a functor (ACU 2015). -/
@[simps]
def precomp {E : Type u₃} [Category.{v₃} E] (G : E ⥤ D) : RelativeMonad (G ⋙ J) where
  obj X := T.obj (G.obj X)
  unit X := T.unit (G.obj X)
  extend f := T.extend f
  extend_unit X := by simp
  unit_extend f := by simp
  extend_comp f g := by simp

end RelativeMonad

/-- The restriction of a monad along a functor (ACU 2015). -/
@[simps]
def Monad.restrict (T : Monad C) (J : D ⥤ C) : RelativeMonad J where
  obj X := T.obj (J.obj X)
  unit X := T.η.app (J.obj X)
  extend f := T.map f ≫ T.μ.app _
  extend_unit X := by simp
  unit_extend f := by
    rw [← T.η.naturality_assoc f, T.left_unit]
    exact Category.comp_id _
  extend_comp f g := by simp [Monad.assoc, T.mu_naturality_assoc]

/-- A monad is a monad relative to the identity functor. -/
abbrev Monad.toRelativeMonad (T : Monad C) : RelativeMonad (𝟭 C) := T.restrict (𝟭 C)

/-- A monad relative to the identity functor is a monad (Altenkirch, Chapman, Uustalu 2015). -/
@[simps! obj map]
def RelativeMonad.toMonad (T : RelativeMonad (𝟭 C)) : Monad C where
  toFunctor := T.toFunctor
  η := { app X := T.unit X, naturality := by intro X Y f; simp [RelativeMonad.toFunctor] }
  μ := { app X := T.extend (𝟙 (T.obj X)),
         naturality := by intro X Y f; simp [RelativeMonad.toFunctor, ← RelativeMonad.extend_comp] }
  assoc X := by simp [RelativeMonad.toFunctor, ← RelativeMonad.extend_comp]
  left_unit X := T.unit_extend (𝟙 (T.obj X))
  right_unit X := by simp [RelativeMonad.toFunctor, ← RelativeMonad.extend_comp]

/-- The round trip from a monad through the relative monad along the identity. -/
def Monad.toRelativeMonadToMonadIso (T : Monad C) : T.toRelativeMonad.toMonad ≅ T :=
  by
  refine MonadIso.mk (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ?_ ?_
  · intro X Y f
    simp [Monad.toRelativeMonad, Monad.restrict, RelativeMonad.toMonad, RelativeMonad.toFunctor]
  · intro X
    simp [Monad.toRelativeMonad, Monad.restrict, RelativeMonad.toMonad, RelativeMonad.toFunctor]
  · intro X
    simp [Monad.toRelativeMonad, Monad.restrict, RelativeMonad.toMonad, RelativeMonad.toFunctor]

/-- The round trip from a relative monad along the identity through the monad. -/
theorem RelativeMonad.toRelativeMonad_toMonad (T : RelativeMonad (𝟭 C)) :
    T.toMonad.toRelativeMonad = T := by
  obtain ⟨obj, unit, extend, eu, ue, ec⟩ := T
  simp only [Monad.toRelativeMonad, Monad.restrict, RelativeMonad.toMonad]
  congr
  funext X Y f
  simp only [RelativeMonad.toFunctor_map, Functor.id_map]
  refine (ec (f ≫ unit _) (𝟙 _)).symm.trans (congrArg extend ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (ue (𝟙 _))).trans (Category.comp_id f))

/-- The Kleisli category of a monad maps to the Kleisli category of its relative form. -/
def Monad.kleisliToRelative (T : Monad C) :
    CategoryTheory.Kleisli T ⥤ T.toRelativeMonad.Kleisli where
  obj X := .mk _ X.of
  map f := ⟨f.of⟩
  map_id X := by cat_disch
  map_comp f g := by cat_disch

/-- The comparison of the two Kleisli categories of a monad is fully faithful (and bijective on
objects). -/
def Monad.kleisliToRelativeFullyFaithful (T : Monad C) : T.kleisliToRelative.FullyFaithful where
  preimage f := .mk f.of
  map_preimage f := by cat_disch
  preimage_map f := by cat_disch

/-- The relative monad on finite types of a monad on types. For `m` the state monad
transformer over `PMF` this is the relative monad `T X = S → PMF (X × S)`. -/
def finRelativeMonad (m : Type u → Type u) [_root_.Monad m] [LawfulMonad m] :
    RelativeMonad FintypeCat.incl.{u} :=
  (ofTypeMonad m).restrict _

end Relative

/-! ## Identity-on-objects functors as relative monads along the Yoneda embedding -/

section Yoneda

variable {C : Type u₁} [Category.{v₁} C] {K : Type u₂} [Category.{v₁} K]

lemma yonedaEquiv_yonedaMap (J : C ⥤ K) (X : C) : yonedaEquiv (yonedaMap J X) = 𝟙 (J.obj X) := by
  rw [yonedaEquiv_apply]
  exact J.map_id X

/-- A functor `J` gives the relative monad `X ↦ K(J -, J X)` along the Yoneda embedding
(Altenkirch, Chapman, Uustalu 2015, the section on arrows). -/
def Functor.yonedaRelativeMonad (J : C ⥤ K) : RelativeMonad (yoneda : C ⥤ Cᵒᵖ ⥤ Type v₁) where
  obj X := J.op ⋙ yoneda.obj (J.obj X)
  unit X := yonedaMap J X
  extend f := Functor.whiskerLeft J.op (yoneda.map (yonedaEquiv f))
  extend_unit X := by
    rw [yonedaEquiv_yonedaMap]
    simp
  unit_extend f := by
    ext ⟨Z⟩ g
    exact map_yonedaEquiv f g
  extend_comp f g := by cat_disch

/-- The Kleisli category of the relative monad of `J` maps to the target of `J`. -/
def Functor.yonedaKleisliComparison (J : C ⥤ K) : J.yonedaRelativeMonad.Kleisli ⥤ K where
  obj X := J.obj X.of
  map f := yonedaEquiv f.of
  map_id X := by
    rw [RelativeMonad.Kleisli.id_of]
    exact yonedaEquiv_yonedaMap J _
  map_comp f g := by cat_disch

/-- The comparison is fully faithful (Yoneda lemma); with `J` bijective on objects the target of
`J` is the Kleisli category of a relative monad. -/
def Functor.yonedaKleisliComparisonFullyFaithful (J : C ⥤ K) :
    J.yonedaKleisliComparison.FullyFaithful where
  preimage f := ⟨yonedaEquiv.symm f⟩
  map_preimage f := by grind only [= yonedaKleisliComparison.eq_def, = Equiv.apply_symm_apply]
  preimage_map f := by
    grind only [= RelativeMonad.Kleisli.category.eq_def, = yonedaKleisliComparison.eq_def,
      = Equiv.symm_apply_apply]

/-- The comparison commutes with the functors from the source. -/
def Functor.toKleisliCompYonedaComparison (J : C ⥤ K) :
    RelativeMonad.Kleisli.toKleisli J.yonedaRelativeMonad ⋙ J.yonedaKleisliComparison ≅ J :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change yonedaEquiv (yoneda.map f ≫ yonedaMap J Y) ≫ 𝟙 _ = 𝟙 _ ≫ J.map f
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Category.comp_id, Category.id_comp]
    rfl)

end Yoneda

end CategoryTheory
