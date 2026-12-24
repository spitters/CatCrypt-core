/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Parameterised monads

A parameterised monad (Atkey, *Parameterised notions of computation*, JFP 2009) on a category
`C` with a type `P` of parameters is given in extension form: for parameters `p q` an object map
`T p q : C → C`, a unit `X ⟶ T p p X` and an extension `(X ⟶ T q r Y) → (T p q X ⟶ T p r Y)`
that composes the parameters, with the three laws of a Kleisli triple. On types the extension form
is `pure : α → T p p α` and `bind : T p q α → (α → T q r β) → T p r β`.

## Main definitions

* `ParamMonad P C`: a parameterised monad.
* `ParamMonad.toFunctor`, `ParamMonad.toMonad`: the functor and the monad at a parameter.
* `ParamMonad.Kleisli`: the Kleisli category, whose objects are pairs of a parameter and an
  object, with `toKleisli` and the fully faithful inclusion `kleisliIncl` of the Kleisli
  category of the monad at a parameter.
* `ParamMonad.Variance`: the action of a category of parameters, contravariant on the first
  and covariant on the second, with the naturality and dinaturality laws of Atkey's definition;
  `Variance.toKleisli` is bijective on objects.
* `Monad.toParamMonad`: a monad is a parameterised monad with one parameter.
* `ParamMonad.ofTypeBind`: a parameterised monad on types from `pure` and `bind`.
* `ixState`: the state monad with changing state type, with `ixStateVariance`.
-/

set_option autoImplicit false

@[expose] public section

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory

open Category

/-! ## Parameterised monads -/

section Param

variable {P : Type u₁} {C : Type u₂} [Category.{v₂} C]

/-- A parameterised monad (Atkey 2009) in extension form: T p q X is a computation that starts
at the parameter p, ends at q and returns X. -/
structure ParamMonad (P : Type u₁) (C : Type u₂) [Category.{v₂} C] where
  /-- The object map. -/
  obj : P → P → C → C
  /-- The unit, which keeps the parameter. -/
  pure (p : P) (X : C) : X ⟶ obj p p X
  /-- The Kleisli extension, which composes the parameters. -/
  extend {p q r : P} {X Y : C} (f : X ⟶ obj q r Y) : obj p q X ⟶ obj p r Y
  extend_pure (p q : P) (X : C) : extend (pure q X) = 𝟙 (obj p q X)
  pure_extend {q r : P} {X Y : C} (f : X ⟶ obj q r Y) : pure q X ≫ extend f = f
  extend_comp {p q r s : P} {X Y Z : C} (f : X ⟶ obj q r Y) (g : Y ⟶ obj r s Z) :
    extend (p := p) (f ≫ extend g) = extend f ≫ extend g

namespace ParamMonad

attribute [simp] extend_pure extend_comp
attribute [reassoc (attr := simp)] pure_extend

variable (T : ParamMonad P C)

/-- The action of T p q on morphisms. -/
def map (p q : P) {X Y : C} (f : X ⟶ Y) : T.obj p q X ⟶ T.obj p q Y :=
  T.extend (f ≫ T.pure q Y)

/-- The functor T p q. -/
@[simps]
def toFunctor (p q : P) : C ⥤ C where
  obj := T.obj p q
  map f := T.map p q f
  map_id X := by simp [map]
  map_comp f g := by simp [map, ← extend_comp]

/-- The objects of the Kleisli category of a parameterised monad: pairs of a parameter and an
object (Atkey 2009). -/
structure Kleisli (T : ParamMonad P C) where
  /-- The parameter. -/
  param : P
  /-- The underlying object. -/
  of : C

namespace Kleisli

variable {T}

/-- A Kleisli morphism from (p, X) to (q, Y) is a morphism from X to T p q Y. -/
structure Hom (a b : Kleisli T) where
  /-- The underlying morphism. -/
  of : a.of ⟶ T.obj a.param b.param b.of

attribute [local ext] Hom

/-- The Kleisli category of a parameterised monad. -/
instance category : Category (Kleisli T) where
  Hom := Hom
  id a := ⟨T.pure a.param a.of⟩
  comp f g := ⟨f.of ≫ T.extend g.of⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[ext]
lemma hom_ext {a b : Kleisli T} {f g : a ⟶ b} (h : f.of = g.of) : f = g := Hom.ext h

/-- Unfolding lemma of the identity of the Kleisli category. -/
@[simp] lemma id_of (a : Kleisli T) : Hom.of (𝟙 a) = T.pure a.param a.of := rfl

/-- Unfolding lemma of the composition of the Kleisli category. -/
@[simp] lemma comp_of {a b c : Kleisli T} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).of = f.of ≫ T.extend g.of := rfl

variable (T)

/-- The functor from the base category to the Kleisli category at the parameter p. -/
@[simps]
def toKleisli (p : P) : C ⥤ Kleisli T where
  obj X := ⟨p, X⟩
  map f := ⟨f ≫ T.pure p _⟩
  map_id X := by ext; simp
  map_comp f g := by ext; simp

end Kleisli

/-- At a fixed parameter a parameterised monad is a monad. -/
@[simps! obj map]
def toMonad (p : P) : Monad C where
  toFunctor := T.toFunctor p p
  η := { app X := T.pure p X, naturality := by intro X Y f; simp [toFunctor, map] }
  μ := { app X := T.extend (𝟙 (T.obj p p X)),
         naturality := by intro X Y f; simp [toFunctor, map, ← extend_comp] }
  assoc X := by simp [toFunctor, map, ← extend_comp]
  left_unit X := by simp [toFunctor]
  right_unit X := by simp [toFunctor, map, ← extend_comp]

-- Open leaf: Kleisli.category_comp_of (Mathlib), then extend_comp from right to left and
-- pure_extend.
/-- The Kleisli category of the monad at p is the full subcategory of the Kleisli category of
the parameterised monad on the objects with parameter p. -/
def kleisliIncl (p : P) : CategoryTheory.Kleisli (T.toMonad p) ⥤ T.Kleisli where
  obj X := ⟨p, X.of⟩
  map f := ⟨f.of⟩
  map_id X := by cat_disch
  map_comp f g := by
    ext
    change f.of ≫ (T.toFunctor p p).map g.of ≫ T.extend (𝟙 _) = f.of ≫ T.extend g.of
    refine congrArg (f.of ≫ ·) ((T.extend_comp (g.of ≫ T.pure p _) (𝟙 _)).symm.trans
      (congrArg T.extend ?_))
    exact (Category.assoc _ _ _).trans
      ((congrArg (g.of ≫ ·) (T.pure_extend _)).trans (Category.comp_id _))

/-- The inclusion of the Kleisli category at a parameter is fully faithful. -/
def kleisliInclFullyFaithful (p : P) : (T.kleisliIncl p).FullyFaithful where
  preimage f := .mk f.of
  map_preimage f := by cat_disch
  preimage_map f := by cat_disch

/-- The action of a category of parameters on a parameterised monad, contravariant in the first
parameter and covariant in the second, with the naturality and dinaturality of the unit and the
extension (Atkey 2009, definition of a parameterised monad). -/
structure Variance {S : Type u₁} [Category.{v₁} S] (T : ParamMonad S C) where
  /-- The contravariant action on the first parameter. -/
  lmap {p p' : S} (u : p' ⟶ p) (q : S) (X : C) : T.obj p q X ⟶ T.obj p' q X
  /-- The covariant action on the second parameter. -/
  rmap (p : S) {q q' : S} (v : q ⟶ q') (X : C) : T.obj p q X ⟶ T.obj p q' X
  lmap_id (p q : S) (X : C) : lmap (𝟙 p) q X = 𝟙 _
  lmap_comp {p p' p'' : S} (u : p' ⟶ p) (u' : p'' ⟶ p') (q : S) (X : C) :
    lmap (u' ≫ u) q X = lmap u q X ≫ lmap u' q X
  rmap_id (p q : S) (X : C) : rmap p (𝟙 q) X = 𝟙 _
  rmap_comp (p : S) {q q' q'' : S} (v : q ⟶ q') (v' : q' ⟶ q'') (X : C) :
    rmap p (v ≫ v') X = rmap p v X ≫ rmap p v' X
  lmap_rmap {p p' q q' : S} (u : p' ⟶ p) (v : q ⟶ q') (X : C) :
    lmap u q X ≫ rmap p' v X = rmap p v X ≫ lmap u q' X
  /-- The unit is dinatural in the parameter. -/
  pure_rmap {p p' : S} (u : p ⟶ p') (X : C) :
    T.pure p X ≫ rmap p u X = T.pure p' X ≫ lmap u p' X
  /-- The extension is natural in the first parameter. -/
  lmap_extend {p p' q r : S} (u : p' ⟶ p) {X Y : C} (f : X ⟶ T.obj q r Y) :
    lmap u q X ≫ T.extend f = T.extend f ≫ lmap u r Y
  /-- The extension is natural in the last parameter. -/
  extend_rmap {p q r r' : S} (v : r ⟶ r') {X Y : C} (f : X ⟶ T.obj q r Y) :
    T.extend (p := p) (f ≫ rmap q v Y) = T.extend f ≫ rmap p v Y
  /-- The extension is dinatural in the middle parameter. -/
  rmap_extend {p q q' r : S} (v : q ⟶ q') {X Y : C} (f : X ⟶ T.obj q' r Y) :
    rmap p v X ≫ T.extend f = T.extend (f ≫ lmap v r Y)

/-- With a category of parameters, the product of the parameters and the base category maps to
the Kleisli category by a functor that is bijective on objects. -/
def Variance.toKleisli {S : Type u₁} [Category.{v₁} S] {T : ParamMonad S C} (V : T.Variance) :
    S × C ⥤ T.Kleisli where
  obj x := ⟨x.1, x.2⟩
  map {x y} f := ⟨f.2 ≫ T.pure x.1 y.2 ≫ V.rmap x.1 f.1 y.2⟩
  map_id x := by ext; simp [V.rmap_id]
  map_comp := by
    intro x y z f g
    ext
    simp only [Kleisli.comp_of, CategoryTheory.prod_comp, CategoryTheory.prod_comp, Category.assoc]
    have key : T.pure x.1 z.2 ≫ V.rmap x.1 (f.1 ≫ g.1) z.2 =
        T.pure y.1 z.2 ≫ V.rmap y.1 g.1 z.2 ≫ V.lmap f.1 z.1 z.2 := by
      rw [← V.lmap_rmap, ← Category.assoc, ← V.pure_rmap, Category.assoc, ← V.rmap_comp]
    rw [V.rmap_extend, pure_extend]
    simp only [Category.assoc, key]

theorem Variance.toKleisli_obj_bijective {S : Type u₁} [Category.{v₁} S] {T : ParamMonad S C}
    (V : T.Variance) : Function.Bijective V.toKleisli.obj :=
  ⟨fun _ _ h => Prod.ext (congrArg Kleisli.param h) (congrArg Kleisli.of h),
    fun a => ⟨(a.param, a.of), rfl⟩⟩

end ParamMonad

/-- A monad is a parameterised monad with one parameter. -/
@[simps]
def Monad.toParamMonad (T : Monad C) : ParamMonad Unit C where
  obj _ _ := T.obj
  pure _ X := T.η.app X
  extend f := T.map f ≫ T.μ.app _
  extend_pure _ _ X := by simp
  pure_extend f := by
    rw [← T.η.naturality_assoc f, T.left_unit]
    exact Category.comp_id _
  extend_comp f g := by simp [Monad.assoc, T.mu_naturality_assoc]

/-- The round trip from a monad through the one-parameter parameterised monad. -/
def Monad.toParamMonadToMonadIso (T : Monad C) :
    T.toParamMonad.toMonad () ≅ T :=
  by
  refine MonadIso.mk (NatIso.ofComponents (fun _ => Iso.refl _) ?_) ?_ ?_
  · intro X Y f
    simp [Monad.toParamMonad, ParamMonad.toMonad, ParamMonad.toFunctor, ParamMonad.map]
  · intro X
    simp [Monad.toParamMonad, ParamMonad.toMonad, ParamMonad.toFunctor, ParamMonad.map]
  · intro X
    simp [Monad.toParamMonad, ParamMonad.toMonad, ParamMonad.toFunctor, ParamMonad.map]

end Param

/-! ## Parameterised monads on types -/

section ParamType

/-- A parameterised monad on types from pure and bind
(pure : α → T p p α, bind : T p q α → (α → T q r β) → T p r β) with the three monad laws. -/
def ParamMonad.ofTypeBind {P : Type u₁} (T : P → P → Type u → Type u)
    (pure : ∀ (p : P) {α : Type u}, α → T p p α)
    (bind : ∀ {p q r : P} {α β : Type u}, T p q α → (α → T q r β) → T p r β)
    (pure_bind : ∀ {p q : P} {α β : Type u} (a : α) (k : α → T p q β), bind (pure p a) k = k a)
    (bind_pure : ∀ {p q : P} {α : Type u} (m : T p q α), bind m (pure q) = m)
    (bind_assoc : ∀ {p q r s : P} {α β γ : Type u} (m : T p q α) (k : α → T q r β)
      (l : β → T r s γ), bind (bind m k) l = bind m fun a => bind (k a) l) :
    ParamMonad P (Type u) where
  obj := T
  pure p _ := TypeCat.ofHom (pure p)
  extend f := TypeCat.ofHom fun m => bind m fun a => f a
  extend_pure p q X := by ext m; simp [bind_pure]
  pure_extend f := by ext a; simp [pure_bind]
  extend_comp f g := by ext m; simp [bind_assoc]

/-- The state monad with changing state type: a computation from the state type S₁ to the state
type S₂ (Atkey 2009, the state example). -/
def ixState : ParamMonad (Type u) (Type u) :=
  ParamMonad.ofTypeBind (fun S₁ S₂ α => S₁ → α × S₂) (fun _ _ a s => (a, s))
    (fun m k s => k (m s).1 (m s).2) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

/-- The state monad with changing state type is functorial in the state types. -/
def ixStateVariance : ixState.{u}.Variance where
  lmap := fun u _ _ => TypeCat.ofHom fun m s => m (u s)
  rmap := fun _ _ _ v _ => TypeCat.ofHom fun m s => ((m s).1, v (m s).2)
  lmap_id p q X := by cat_disch
  lmap_comp u u' q X := by cat_disch
  rmap_id p q X := by cat_disch
  rmap_comp p v v' X := by cat_disch
  lmap_rmap u v X := by cat_disch
  pure_rmap u X := by cat_disch
  lmap_extend u f := by cat_disch
  extend_rmap v f := by cat_disch
  rmap_extend v f := by cat_disch

end ParamType


end CategoryTheory
