/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Strong monads and Freyd structures

A strength of a monad on a monoidal category (Kock, *Strong functors and monoidal monads*, 1972;
Moggi, *Notions of computation and monads*, 1991) is a family `X ⊗ T Y ⟶ T (X ⊗ Y)` with the
laws of unit, associativity and compatibility with the unit and the multiplication.

A Freyd structure on a functor `J : C ⥤ K` from a cartesian category is a Freyd category in the
action form (Levy, *Call-by-push-value*, 2003; Staton, *Freyd categories are enriched Lawvere
theories*, 2014): `J` is bijective on objects, and the objects of `C` act on the morphisms of
`K` so that the action extends the product and is natural in the acting object. The premonoidal
form (Power, Thielecke, *Closed Freyd- and κ-categories*, ICALP 1999) is not formalised here;
`FreydStructure.central` states that the image of `J` is central.

A strong monad gives a Freyd structure on the functor to its Kleisli category. Conversely, a
Freyd structure on a left adjoint `L ⊣ R` gives a strength of the monad of the adjunction,
and the comparison functor from the Kleisli category of that monad to the target of `L` is fully
faithful and bijective on objects.

## Main definitions

* `Monad.Strength T`: a left strength of a monad `T`.
* `FreydStructure J`: a Freyd structure on `J`, with the derived right action
  `FreydStructure.whiskerRight`.
* `Monad.Strength.freydStructure`: the Freyd structure of a strong monad.
* `Adjunction.kleisliComparison`: the comparison from the Kleisli category of the monad of an
  adjunction, with `Adjunction.kleisliComparisonFullyFaithful`.
* `FreydStructure.strength`: the strength of the monad of a right adjoint of a Freyd structure.
-/

set_option autoImplicit false

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Category

/-! ## Strengths and Freyd structures -/

section Freyd

open MonoidalCategory CartesianMonoidalCategory

variable {C : Type u₁} [Category.{v₁} C]

/-- A (left) strength of a monad on a monoidal category (Kock 1972; Moggi 1991). -/
structure Monad.Strength [MonoidalCategory C] (T : Monad C) where
  /-- The strength. -/
  str (X Y : C) : X ⊗ T.obj Y ⟶ T.obj (X ⊗ Y)
  str_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ T.map g) ≫ str X' Y' = str X Y ≫ T.map (f ⊗ₘ g)
  str_unit (Y : C) : str (𝟙_ C) Y ≫ T.map (λ_ Y).hom = (λ_ (T.obj Y)).hom
  str_assoc (X X' Y : C) :
    str (X ⊗ X') Y ≫ T.map (α_ X X' Y).hom =
      (α_ X X' (T.obj Y)).hom ≫ X ◁ str X' Y ≫ str X (X' ⊗ Y)
  str_eta (X Y : C) : X ◁ T.η.app Y ≫ str X Y = T.η.app (X ⊗ Y)
  str_mu (X Y : C) :
    X ◁ T.μ.app Y ≫ str X Y = str X (T.obj Y) ≫ T.map (str X Y) ≫ T.μ.app (X ⊗ Y)

namespace Monad

variable {T : Monad C}

/-- The unit followed by the extension of a morphism is that morphism. -/
@[reassoc (attr := simp)]
theorem eta_map_mu {X Y : C} (h : X ⟶ T.obj Y) : T.η.app X ≫ T.map h ≫ T.μ.app Y = h := by
  rw [← T.η.naturality_assoc h, T.left_unit]
  exact Category.comp_id _

/-- The extension of a morphism followed by the unit is the morphism. -/
@[reassoc (attr := simp)]
theorem map_comp_eta_mu {X Y : C} (h : X ⟶ Y) : T.map (h ≫ T.η.app Y) ≫ T.μ.app Y = T.map h := by
  rw [T.map_comp, Category.assoc, T.right_unit, Category.comp_id]

end Monad

namespace Monad.Strength

variable [MonoidalCategory C] {T : Monad C} (s : T.Strength)

/-- The strength is natural in the second argument. -/
@[reassoc]
theorem str_whiskerLeft_map (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ T.map g ≫ s.str X Y' = s.str X Y ≫ T.map (X ◁ g) := by
  simpa using s.str_naturality (𝟙 X) g

/-- The strength is natural in the first argument. -/
@[reassoc]
theorem str_whiskerRight {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ T.obj Y ≫ s.str X' Y = s.str X Y ≫ T.map (f ▷ Y) := by
  simpa using s.str_naturality f (𝟙 Y)

end Monad.Strength

variable [CartesianMonoidalCategory C] {K : Type u₂} [Category.{v₂} K]

/-- A Freyd structure on a functor J from a cartesian category (Levy 2003; Staton 2014): J is
bijective on objects and the base category acts on the morphisms of the target, extending the
product. In the premonoidal form (Power, Thielecke 1999) the target is a premonoidal category and
J a strict premonoidal functor with central image; of that form only the centrality is stated
here (FreydStructure.central). -/
structure FreydStructure (J : C ⥤ K) where
  /-- The action of an object of the base category on a morphism of the target. -/
  whiskerLeft (X : C) {Y Z : C} (f : J.obj Y ⟶ J.obj Z) : J.obj (X ⊗ Y) ⟶ J.obj (X ⊗ Z)
  obj_bijective : Function.Bijective J.obj
  whiskerLeft_id (X Y : C) : whiskerLeft X (𝟙 (J.obj Y)) = 𝟙 (J.obj (X ⊗ Y))
  whiskerLeft_comp (X : C) {Y Z W : C} (f : J.obj Y ⟶ J.obj Z) (g : J.obj Z ⟶ J.obj W) :
    whiskerLeft X (f ≫ g) = whiskerLeft X f ≫ whiskerLeft X g
  /-- The action extends the product. -/
  whiskerLeft_map (X : C) {Y Z : C} (f : Y ⟶ Z) : whiskerLeft X (J.map f) = J.map (X ◁ f)
  /-- The action is natural in the acting object: the image of J is central. -/
  map_whiskerRight_comm {X X' : C} (g : X ⟶ X') {Y Z : C} (f : J.obj Y ⟶ J.obj Z) :
    J.map (g ▷ Y) ≫ whiskerLeft X' f = whiskerLeft X f ≫ J.map (g ▷ Z)
  whiskerLeft_unit {Y Z : C} (f : J.obj Y ⟶ J.obj Z) :
    whiskerLeft (𝟙_ C) f ≫ J.map (λ_ Z).hom = J.map (λ_ Y).hom ≫ f
  whiskerLeft_assoc (X X' : C) {Y Z : C} (f : J.obj Y ⟶ J.obj Z) :
    whiskerLeft (X ⊗ X') f ≫ J.map (α_ X X' Z).hom =
      J.map (α_ X X' Y).hom ≫ whiskerLeft X (whiskerLeft X' f)

namespace FreydStructure

variable {J : C ⥤ K} (F : FreydStructure J)

variable [BraidedCategory C]

/-- The right action, obtained from the left action and the symmetry of the product. -/
def whiskerRight {Y Z : C} (f : J.obj Y ⟶ J.obj Z) (X : C) : J.obj (Y ⊗ X) ⟶ J.obj (Z ⊗ X) :=
  J.map (β_ Y X).hom ≫ F.whiskerLeft X f ≫ J.map (β_ Z X).inv

theorem whiskerRight_map {Y Z : C} (f : Y ⟶ Z) (X : C) :
    F.whiskerRight (J.map f) X = J.map (f ▷ X) := by
  rw [whiskerRight, F.whiskerLeft_map, ← J.map_comp, ← J.map_comp,
    ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The image of J is central (Power, Thielecke 1999, definition of a Freyd category): a
morphism of the base category commutes with every morphism of the target in the two orders of
whiskering. -/
theorem central {X X' Y Z : C} (g : X ⟶ X') (f : J.obj Y ⟶ J.obj Z) :
    F.whiskerRight (J.map g) Y ≫ F.whiskerLeft X' f =
      F.whiskerLeft X f ≫ F.whiskerRight (J.map g) Z := by
  simp [whiskerRight_map, F.map_whiskerRight_comm]

end FreydStructure

-- Open leaves, each one law of the strength after Kleisli.category_comp_of:
-- whiskerLeft_comp by str_mu and str_naturality; whiskerLeft_map by
-- str_eta; map_whiskerRight_comm by str_naturality and whisker_exchange; whiskerLeft_unit by
-- str_unit; whiskerLeft_assoc by str_assoc. Power, Robinson, Premonoidal categories and notions of
-- computation (1997); Moggi 1991.
/-- A strong monad on a cartesian category gives a Freyd structure on the functor to its
Kleisli category (Power, Thielecke 1999; Levy, Power, Thielecke 2003). -/
def Monad.Strength.freydStructure {T : Monad C} (s : T.Strength) :
    FreydStructure (Kleisli.Adjunction.toKleisli T) where
  whiskerLeft X _ Z f := .mk (X ◁ f.of ≫ s.str X Z)
  obj_bijective := ⟨fun _ _ h => congrArg Kleisli.of h, fun X => ⟨X.of, rfl⟩⟩
  whiskerLeft_id X Y := by
    ext
    exact s.str_eta X Y
  whiskerLeft_comp := by
    intro X Y Z W f g
    ext
    simp only [Kleisli.category_comp_of, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    simp only [Kleisli.Adjunction.toKleisli_obj_of]
    rw [s.str_mu, s.str_whiskerLeft_map_assoc]
    simp
  whiskerLeft_map := by
    intro X Y Z f
    ext
    simp [s.str_eta]
  map_whiskerRight_comm := by
    intro X X' g Y Z f
    ext
    simp only [Kleisli.category_comp_of, Kleisli.Adjunction.toKleisli_map_of,
      Kleisli.Adjunction.toKleisli_obj_of, Category.assoc, Monad.eta_map_mu,
      Monad.map_comp_eta_mu]
    rw [← MonoidalCategory.whisker_exchange_assoc, s.str_whiskerRight]
  whiskerLeft_unit := by
    intro Y Z f
    ext
    simp only [Kleisli.category_comp_of, Kleisli.Adjunction.toKleisli_map_of,
      Kleisli.Adjunction.toKleisli_obj_of, Category.assoc, Monad.map_comp_eta_mu]
    erw [Monad.eta_map_mu f.of]
    rw [s.str_unit Z]
    exact MonoidalCategory.leftUnitor_naturality f.of
  whiskerLeft_assoc := by
    intro X X' Y Z f
    ext
    simp only [Kleisli.category_comp_of, Kleisli.Adjunction.toKleisli_map_of,
      Kleisli.Adjunction.toKleisli_obj_of, Category.assoc, Monad.eta_map_mu,
      Monad.map_comp_eta_mu]
    rw [s.str_assoc X X' Z, ← Category.assoc, MonoidalCategory.associator_naturality_right]
    simp

/-- The functor to the Kleisli category of a monad has a right adjoint (Mathlib,
Kleisli.Adjunction.adj): the Freyd structure of a strong monad satisfies the hypothesis of
FreydStructure.strength. -/
example (T : Monad C) : (Kleisli.Adjunction.toKleisli T).IsLeftAdjoint :=
  ⟨_, ⟨Kleisli.Adjunction.adj T⟩⟩

end Freyd

/-! ## A Freyd structure whose functor has a right adjoint comes from a strong monad -/

section Converse

open MonoidalCategory CartesianMonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] {K : Type u₂} [Category.{v₂} K]
  {L : C ⥤ K} {R : K ⥤ C}

/-- The comparison functor from the Kleisli category of the monad of an adjunction. -/
def Adjunction.kleisliComparison (adj : L ⊣ R) : Kleisli adj.toMonad ⥤ K where
  obj X := L.obj X.of
  map f := L.map f.of ≫ adj.counit.app _
  map_id X := adj.left_triangle_components X.of
  map_comp f g := by
    simp only [Kleisli.category_comp_of, Functor.map_comp]
    simp [Adjunction.toMonad]

/-- The transpose of the counit-composite of a morphism into `R (L B)` is that morphism. -/
theorem Adjunction.homEquiv_map_comp_counit (adj : L ⊣ R) {A B : C} (g : A ⟶ R.obj (L.obj B)) :
    adj.homEquiv A (L.obj B) (L.map g ≫ adj.counit.app (L.obj B)) = g := by
  simp [adj.homEquiv_unit]

/-- The counit-composite of the image of a transpose is the original morphism. -/
theorem Adjunction.map_homEquiv_comp_counit (adj : L ⊣ R) {A B : C} (g : L.obj A ⟶ L.obj B) :
    L.map (adj.homEquiv A (L.obj B) g) ≫ adj.counit.app (L.obj B) = g := by
  simp [adj.homEquiv_unit]

/-- The Kleisli comparison functor is fully faithful (Mac Lane, CWM, VI.5, Theorem 2). -/
def Adjunction.kleisliComparisonFullyFaithful (adj : L ⊣ R) :
    adj.kleisliComparison.FullyFaithful where
  preimage {X Y} g := .mk (adj.homEquiv X.of (L.obj Y.of) g)
  map_preimage {X Y} f := adj.map_homEquiv_comp_counit (show L.obj X.of ⟶ L.obj Y.of from f)
  preimage_map f := by
    ext
    exact adj.homEquiv_map_comp_counit f.of

/-- The Kleisli comparison functor commutes with the left adjoints. -/
def Adjunction.toKleisliCompKleisliComparison (adj : L ⊣ R) :
    Kleisli.Adjunction.toKleisli adj.toMonad ⋙ adj.kleisliComparison ≅ L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    simp only [Adjunction.kleisliComparison, Functor.comp_obj,
      Kleisli.Adjunction.toKleisli_obj_of, Functor.comp_map, Kleisli.Adjunction.toKleisli_map_of,
      Adjunction.toMonad_η, Functor.map_comp, Iso.refl_hom, comp_id, id_comp]
    exact (Category.assoc _ _ _).trans
      ((congrArg (L.map f ≫ ·) (adj.left_triangle_components Y)).trans (Category.comp_id _)))

variable [CartesianMonoidalCategory C]

namespace FreydStructure

variable (F : FreydStructure L)

/-- The action of `X` on a composite whose first factor comes from the base category. -/
theorem whiskerLeft_map_comp (X : C) {Y Y' Z : C} (u : Y ⟶ Y') (g : L.obj Y' ⟶ L.obj Z) :
    F.whiskerLeft X (L.map u ≫ g) = L.map (X ◁ u) ≫ F.whiskerLeft X g := by
  rw [F.whiskerLeft_comp, F.whiskerLeft_map]

/-- The action of `X` on a composite whose second factor comes from the base category. -/
theorem whiskerLeft_comp_map (X : C) {Y Z Z' : C} (g : L.obj Y ⟶ L.obj Z) (v : Z ⟶ Z') :
    F.whiskerLeft X (g ≫ L.map v) = F.whiskerLeft X g ≫ L.map (X ◁ v) := by
  rw [F.whiskerLeft_comp, F.whiskerLeft_map]

end FreydStructure

omit [CartesianMonoidalCategory C] in
/-- The transpose of the counit at `L Y` is the identity of `R (L Y)`. -/
theorem Adjunction.homEquiv_counit_app (adj : L ⊣ R) (Y : C) :
    adj.homEquiv _ _ (adj.counit.app (L.obj Y)) = 𝟙 (R.obj (L.obj Y)) := by
  simp [adj.homEquiv_unit]

/-- Naturality of the transpose of the whiskered counit in the acting object. -/
theorem FreydStructure.str_whiskerRight (F : FreydStructure L) (adj : L ⊣ R) {X X' : C}
    (f : X ⟶ X') (Y : C) :
    f ▷ R.obj (L.obj Y) ≫ adj.homEquiv _ _ (F.whiskerLeft X' (adj.counit.app (L.obj Y))) =
      adj.homEquiv _ _ (F.whiskerLeft X (adj.counit.app (L.obj Y))) ≫ R.map (L.map (f ▷ Y)) := by
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
  congr 1
  exact F.map_whiskerRight_comm f (adj.counit.app (L.obj Y))

/-- Naturality of the transpose of the whiskered counit in the base morphism. -/
theorem FreydStructure.str_whiskerLeft (F : FreydStructure L) (adj : L ⊣ R) (X : C) {Y Y' : C}
    (g : Y ⟶ Y') :
    X ◁ R.map (L.map g) ≫ adj.homEquiv _ _ (F.whiskerLeft X (adj.counit.app (L.obj Y'))) =
      adj.homEquiv _ _ (F.whiskerLeft X (adj.counit.app (L.obj Y))) ≫ R.map (L.map (X ◁ g)) := by
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
  congr 1
  rw [← F.whiskerLeft_map_comp, ← F.whiskerLeft_comp_map]
  congr 1
  exact (adj.counit.naturality (L.map g)).symm.symm

/-- The strength of the monad of a right adjoint of a Freyd structure: the transpose of the
action on the counit (Levy, Power, Thielecke 2003; Power, Thielecke 1999). -/
def FreydStructure.strength (F : FreydStructure L) (adj : L ⊣ R) : adj.toMonad.Strength where
  str X Y := adj.homEquiv _ _ (F.whiskerLeft X (adj.counit.app (L.obj Y)))
  str_naturality {X X' Y Y'} f g := by
    erw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
      F.str_whiskerLeft adj X' g, ← Category.assoc, F.str_whiskerRight adj f Y, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  str_unit Y := by
    erw [← adj.homEquiv_naturality_right, F.whiskerLeft_unit, adj.homEquiv_naturality_left,
      adj.homEquiv_counit_app, Category.comp_id]
  str_assoc X X' Y := by
    erw [← adj.homEquiv_naturality_right, F.whiskerLeft_assoc, ← adj.homEquiv_naturality_left,
      ← F.whiskerLeft_map_comp, adj.map_homEquiv_comp_counit, ← adj.homEquiv_naturality_left]
  str_eta X Y := by
    erw [← adj.homEquiv_naturality_left, ← F.whiskerLeft_map_comp,
      adj.left_triangle_components, F.whiskerLeft_id, adj.homEquiv_unit, Functor.map_id,
      Category.comp_id]
    rfl
  str_mu X Y := by
    have h1 : ∀ φ : L.obj (X ⊗ R.obj (L.obj Y)) ⟶ L.obj (X ⊗ Y),
        adj.toMonad.map (adj.homEquiv _ _ φ) ≫ adj.toMonad.μ.app (X ⊗ Y) = R.map φ := fun φ => by
      change R.map (L.map (adj.homEquiv _ _ φ)) ≫ R.map (adj.counit.app (L.obj (X ⊗ Y))) = R.map φ
      rw [← R.map_comp, adj.map_homEquiv_comp_counit]
    erw [← adj.homEquiv_naturality_left, ← F.whiskerLeft_map_comp, h1,
      ← adj.homEquiv_naturality_right, ← F.whiskerLeft_comp]
    congr 2
    exact adj.counit.naturality (adj.counit.app (L.obj Y))

/-- The Kleisli comparison is bijective on objects for a Freyd structure. -/
theorem FreydStructure.kleisliComparison_obj_bijective (F : FreydStructure L) (adj : L ⊣ R) :
    Function.Bijective adj.kleisliComparison.obj :=
  ⟨fun X Y h => by cases X; cases Y; exact congrArg _ (F.obj_bijective.1 h),
    fun k => (F.obj_bijective.2 k).elim fun c hc => ⟨.mk _ c, hc⟩⟩

/-- The Kleisli comparison carries the Freyd structure of the strength to the given one. With
kleisliComparisonFullyFaithful and kleisliComparison_obj_bijective: a Freyd structure whose
functor has a right adjoint is, up to an isomorphism of categories under the base category, the
Freyd structure of a strong monad. -/
theorem FreydStructure.kleisliComparison_whiskerLeft (F : FreydStructure L) (adj : L ⊣ R)
    (X : C) {Y Z : C} (f : (Kleisli.Adjunction.toKleisli adj.toMonad).obj Y ⟶
      (Kleisli.Adjunction.toKleisli adj.toMonad).obj Z) :
    adj.kleisliComparison.map ((F.strength adj).freydStructure.whiskerLeft X f) =
      F.whiskerLeft X (adj.kleisliComparison.map f) := by
  change L.map (X ◁ f.of ≫ adj.homEquiv _ _ (F.whiskerLeft X (adj.counit.app (L.obj Z)))) ≫
    adj.counit.app (L.obj (X ⊗ Z)) = F.whiskerLeft X (L.map f.of ≫ adj.counit.app (L.obj Z))
  rw [L.map_comp, Category.assoc, adj.map_homEquiv_comp_counit]
  exact (F.whiskerLeft_map_comp X f.of (adj.counit.app (L.obj Z))).symm

end Converse

end CategoryTheory
