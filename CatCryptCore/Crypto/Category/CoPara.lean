/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import CatCryptCore.Crypto.UCMonad

/-!
# The coPara Bicategory of a Monoidal Category

Given a monoidal category `(C, ⊗, 𝟙_C)`, this file constructs the **coPara
bicategory** `coPara C` (Capucci–Gavranović–Hedges–Rischel,
*Towards Foundations of Categorical Cybernetics*, ACT 2021).

## 0/1/2-cells

* **0-cells**: objects of `C` (wrapped in `CoParaObj C`).
* **1-cells** `A → B`: pairs `⟨P, f⟩` with `P : C` (the *parameter*) and
  `f : A ⟶ B ⊗ P`.
* **2-cells** `⟨P, f⟩ ⇒ ⟨P', f'⟩`: morphisms `σ : P ⟶ P'` such that
  `f ≫ (B ◁ σ) = f'`.
* **Vertical composition**: composition of `σ` in `C`.
* **Horizontal composition**:
  `⟨P, f⟩ ; ⟨Q, g⟩ = ⟨Q ⊗ P, f ≫ (g ▷ P) ≫ α_⟩`. The parameter ordering
  matches `ProtBicat`: the *first* protocol's parameter ends up on the right.
* **Identity 1-cell** `A → A`: `⟨𝟙_ C, (ρ_ A).inv⟩`.

## Status

All bicategory laws are proved. The proofs of the comm-fields rely on
the `monoidal` tactic from `Mathlib.Tactic.CategoryTheory.Monoidal.Basic`,
which decides the coherence diagrams arising from pasting unitors and
associators.

## Specialisation to the Kleisli case

The protocol bicategory `ProtBicat T` (`CatCryptCore.Category.ProtBicat`) is
`coPara C` for `C = Kl T` with the cocartesian monoidal structure (`⊗ = ⊕`, unit
`Empty`). The end of this file tabulates the correspondence of cells and gives the
data-level bijection `KleisliComparison.ofProtObj` / `KleisliComparison.toProtObj`.
The cocartesian monoidal structure on `KleisliCat T` and the comparison of 1-cells over
it are not part of this module.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Category

open CategoryTheory MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-! ## Carrier of 0-cells -/

/-- Carrier wrapper for the 0-cells of the coPara bicategory.
    Definitionally just `C`, but a fresh type prevents instance clashes. -/
@[ext]
structure CoParaObj where
  /-- The underlying object of `C`. -/
  out : C

/-! ## 1-cells -/

variable {C}

/-- A 1-cell `A → B` in `coPara C`: a parameter `P` together with a
    parametric map `proc : A ⟶ B ⊗ P`. -/
structure CoPara1 (A B : CoParaObj C) where
  /-- The parameter object. -/
  param : C
  /-- The parametric map. -/
  proc : A.out ⟶ B.out ⊗ param

namespace CoPara1

/-- Identity 1-cell on `A`: parameter `𝟙_ C`, process `(ρ_ A).inv`. -/
@[simps]
def id (A : CoParaObj C) : CoPara1 A A where
  param := 𝟙_ C
  proc  := (ρ_ A.out).inv

/-- Horizontal composition of 1-cells. The parameter ordering is
    `Q.param ⊗ F.param` so that the first protocol's parameter sits on
    the right of the tensor — this matches `ProtBicat`'s
    `iface = P.iface ⊕ Q.iface` with the cocartesian convention. -/
@[simps]
def hcomp {A B D : CoParaObj C} (F : CoPara1 A B) (G : CoPara1 B D) :
    CoPara1 A D where
  param := G.param ⊗ F.param
  proc  := F.proc ≫ (G.proc ▷ F.param) ≫ (α_ D.out G.param F.param).hom

end CoPara1

/-! ## 2-cells -/

/-- A 2-cell `⟨P, f⟩ ⇒ ⟨P', f'⟩`: a reparametrisation `σ : P ⟶ P'`
    such that the triangle `f ≫ (B ◁ σ) = f'` commutes. -/
structure CoPara2 {A B : CoParaObj C} (F G : CoPara1 A B) where
  /-- The parameter morphism. -/
  reparam : F.param ⟶ G.param
  /-- Coherence with the underlying parametric maps. -/
  comm    : F.proc ≫ B.out ◁ reparam = G.proc

namespace CoPara2

variable {A B : CoParaObj C}

/-- Extensionality: a 2-cell is determined by its `reparam` field. -/
@[ext]
theorem ext {F G : CoPara1 A B} {η θ : CoPara2 F G}
    (h : η.reparam = θ.reparam) : η = θ := by
  cases η; cases θ; subst h; rfl

/-- The identity 2-cell `F ⇒ F`. -/
@[simps]
def id (F : CoPara1 A B) : CoPara2 F F where
  reparam := 𝟙 F.param
  comm    := by simp

/-- Vertical composition of 2-cells. -/
@[simps]
def comp {F G H : CoPara1 A B}
    (η : CoPara2 F G) (θ : CoPara2 G H) : CoPara2 F H where
  reparam := η.reparam ≫ θ.reparam
  comm    := by
    have hστ : B.out ◁ (η.reparam ≫ θ.reparam)
             = B.out ◁ η.reparam ≫ B.out ◁ θ.reparam :=
      MonoidalCategory.whiskerLeft_comp _ _ _
    rw [hστ, ← Category.assoc, η.comm, θ.comm]

end CoPara2

/-! ## Hom-category structure -/

instance coParaHomCategory (A B : CoParaObj C) :
    Category.{v, max u v} (CoPara1 A B) where
  Hom F G := CoPara2 F G
  id F := CoPara2.id F
  comp η θ := CoPara2.comp η θ
  id_comp _ := by apply CoPara2.ext; simp [CoPara2.comp, CoPara2.id]
  comp_id _ := by apply CoPara2.ext; simp [CoPara2.comp, CoPara2.id]
  assoc _ _ _ := by apply CoPara2.ext; simp [CoPara2.comp, Category.assoc]

/-! ## CategoryStruct on `CoParaObj C` -/

instance coParaCategoryStruct : CategoryStruct (CoParaObj C) where
  Hom A B := CoPara1 A B
  id A := CoPara1.id A
  comp F G := CoPara1.hcomp F G

/-- Bridge: the hom-category instance Mathlib's `Bicategory`
    typeclass expects on `A ⟶ B`. -/
instance coParaHomCategory' (A B : CoParaObj C) :
    Category.{v, max u v} (A ⟶ B) :=
  inferInstanceAs (Category (CoPara1 A B))

/-! ## Bicategorical 2-cells: whiskerings, associator, unitors -/

namespace Bicat

variable {A B D E : CoParaObj C}

/-- Left whiskering `wkLeft F θ : F.hcomp G ⇒ F.hcomp H`. -/
@[simps]
def wkLeft (F : CoPara1 A B) {G H : CoPara1 B D} (θ : CoPara2 G H) :
    CoPara2 (F.hcomp G) (F.hcomp H) where
  reparam := θ.reparam ▷ F.param
  comm := by
    dsimp [CoPara1.hcomp]
    rw [Category.assoc, Category.assoc]
    have hα : (α_ D.out G.param F.param).hom ≫ D.out ◁ θ.reparam ▷ F.param
            = (D.out ◁ θ.reparam) ▷ F.param ≫ (α_ D.out H.param F.param).hom :=
      (associator_naturality_middle D.out θ.reparam F.param).symm
    rw [hα, ← Category.assoc (G.proc ▷ F.param) ((D.out ◁ θ.reparam) ▷ F.param) _,
        ← MonoidalCategory.comp_whiskerRight, θ.comm]

/-- Right whiskering `wkRight η G : F.hcomp G ⇒ F'.hcomp G`. -/
@[simps]
def wkRight {F F' : CoPara1 A B} (η : CoPara2 F F') (G : CoPara1 B D) :
    CoPara2 (F.hcomp G) (F'.hcomp G) where
  reparam := G.param ◁ η.reparam
  comm := by
    dsimp [CoPara1.hcomp]
    rw [Category.assoc, Category.assoc]
    have hα : (α_ D.out G.param F.param).hom ≫ D.out ◁ G.param ◁ η.reparam
            = ((D.out ⊗ G.param) ◁ η.reparam) ≫ (α_ D.out G.param F'.param).hom :=
      (associator_naturality_right D.out G.param η.reparam).symm
    rw [hα]
    have hex : G.proc ▷ F.param ≫ (D.out ⊗ G.param) ◁ η.reparam
             = B.out ◁ η.reparam ≫ G.proc ▷ F'.param :=
      (whisker_exchange G.proc η.reparam).symm
    rw [← Category.assoc (G.proc ▷ F.param) ((D.out ⊗ G.param) ◁ η.reparam) _, hex,
        Category.assoc, ← Category.assoc F.proc _ _, η.comm]

/-- Associator (hom): `(F.hcomp G).hcomp H ⇒ F.hcomp (G.hcomp H)`. -/
@[simps]
def assocHom (F : CoPara1 A B) (G : CoPara1 B D) (H : CoPara1 D E) :
    CoPara2 ((F.hcomp G).hcomp H) (F.hcomp (G.hcomp H)) where
  reparam := (α_ H.param G.param F.param).inv
  comm := by
    dsimp [CoPara1.hcomp]
    monoidal

/-- Associator (inv): `F.hcomp (G.hcomp H) ⇒ (F.hcomp G).hcomp H`. -/
@[simps]
def assocInv (F : CoPara1 A B) (G : CoPara1 B D) (H : CoPara1 D E) :
    CoPara2 (F.hcomp (G.hcomp H)) ((F.hcomp G).hcomp H) where
  reparam := (α_ H.param G.param F.param).hom
  comm := by
    dsimp [CoPara1.hcomp]
    monoidal

/-- Left unitor (hom): `(id A).hcomp F ⇒ F`. -/
@[simps]
def leftUnitorHom (F : CoPara1 A B) : CoPara2 ((CoPara1.id A).hcomp F) F where
  reparam := (ρ_ F.param).hom
  comm := by
    dsimp [CoPara1.hcomp, CoPara1.id]
    monoidal

/-- Left unitor (inv): `F ⇒ (id A).hcomp F`. -/
@[simps]
def leftUnitorInv (F : CoPara1 A B) : CoPara2 F ((CoPara1.id A).hcomp F) where
  reparam := (ρ_ F.param).inv
  comm := by
    dsimp [CoPara1.hcomp, CoPara1.id]
    monoidal

/-- Right unitor (hom): `F.hcomp (id B) ⇒ F`. -/
@[simps]
def rightUnitorHom (F : CoPara1 A B) : CoPara2 (F.hcomp (CoPara1.id B)) F where
  reparam := (λ_ F.param).hom
  comm := by
    dsimp [CoPara1.hcomp, CoPara1.id]
    monoidal

/-- Right unitor (inv): `F ⇒ F.hcomp (id B)`. -/
@[simps]
def rightUnitorInv (F : CoPara1 A B) : CoPara2 F (F.hcomp (CoPara1.id B)) where
  reparam := (λ_ F.param).inv
  comm := by
    dsimp [CoPara1.hcomp, CoPara1.id]
    monoidal

/-! ## Round-trip identities for the structural 2-cells -/

theorem assoc_hom_inv (F : CoPara1 A B) (G : CoPara1 B D) (H : CoPara1 D E) :
    CoPara2.comp (assocHom F G H) (assocInv F G H)
      = CoPara2.id ((F.hcomp G).hcomp H) := by
  apply CoPara2.ext
  exact Iso.inv_hom_id _

theorem assoc_inv_hom (F : CoPara1 A B) (G : CoPara1 B D) (H : CoPara1 D E) :
    CoPara2.comp (assocInv F G H) (assocHom F G H)
      = CoPara2.id (F.hcomp (G.hcomp H)) := by
  apply CoPara2.ext
  exact Iso.hom_inv_id _

theorem leftUnitor_hom_inv (F : CoPara1 A B) :
    CoPara2.comp (leftUnitorHom F) (leftUnitorInv F)
      = CoPara2.id ((CoPara1.id A).hcomp F) := by
  apply CoPara2.ext
  exact Iso.hom_inv_id _

theorem leftUnitor_inv_hom (F : CoPara1 A B) :
    CoPara2.comp (leftUnitorInv F) (leftUnitorHom F) = CoPara2.id F := by
  apply CoPara2.ext
  exact Iso.inv_hom_id _

theorem rightUnitor_hom_inv (F : CoPara1 A B) :
    CoPara2.comp (rightUnitorHom F) (rightUnitorInv F)
      = CoPara2.id (F.hcomp (CoPara1.id B)) := by
  apply CoPara2.ext
  exact Iso.hom_inv_id _

theorem rightUnitor_inv_hom (F : CoPara1 A B) :
    CoPara2.comp (rightUnitorInv F) (rightUnitorHom F) = CoPara2.id F := by
  apply CoPara2.ext
  exact Iso.inv_hom_id _

end Bicat

/-! ## The bicategory instance -/

open Bicat

/-- The coPara bicategory of a monoidal category `C`. -/
instance coParaBicategory : Bicategory.{v, max u v, u} (CoParaObj C) where
  homCategory A B := coParaHomCategory' A B
  whiskerLeft {_ _ _} F {_ _} θ := wkLeft F θ
  whiskerRight {_ _ _} {_ _} η G := wkRight η G
  associator F G H :=
    { hom := assocHom F G H
      inv := assocInv F G H
      hom_inv_id := assoc_hom_inv F G H
      inv_hom_id := assoc_inv_hom F G H }
  leftUnitor F :=
    { hom := leftUnitorHom F
      inv := leftUnitorInv F
      hom_inv_id := leftUnitor_hom_inv F
      inv_hom_id := leftUnitor_inv_hom F }
  rightUnitor F :=
    { hom := rightUnitorHom F
      inv := rightUnitorInv F
      hom_inv_id := rightUnitor_hom_inv F
      inv_hom_id := rightUnitor_inv_hom F }
  whiskerLeft_id := by
    intro a b c F G
    apply CoPara2.ext
    change 𝟙 G.param ▷ F.param = 𝟙 (G.param ⊗ F.param)
    exact MonoidalCategory.id_whiskerRight _ _
  whiskerLeft_comp := by
    intro a b c F G H I η θ
    apply CoPara2.ext
    change (η.reparam ≫ θ.reparam) ▷ F.param = η.reparam ▷ F.param ≫ θ.reparam ▷ F.param
    exact MonoidalCategory.comp_whiskerRight _ _ _
  id_whiskerLeft := by
    intro a b F G η
    apply CoPara2.ext
    -- LHS: (wkLeft (𝟙 a) η).reparam = η.reparam ▷ (𝟙_ C)
    -- RHS: (leftUnitorHom F ≫ η ≫ leftUnitorInv G).reparam
    --    = (ρ_ F.param).hom ≫ η.reparam ≫ (ρ_ G.param).inv
    change η.reparam ▷ (𝟙_ C) = (ρ_ F.param).hom ≫ η.reparam ≫ (ρ_ G.param).inv
    monoidal
  comp_whiskerLeft := by
    intro a b c d F G H H' η
    apply CoPara2.ext
    -- Goal (after .reparam projection):
    --   (η.reparam ▷ (G.param ⊗ F.param))
    --     = (α H G F).inv ≫ ((η.reparam ▷ G.param) ▷ F.param) ≫ (α H' G F).hom
    -- This is associator naturality in the left slot, rotated.
    change η.reparam ▷ ((F.hcomp G).param) =
      (assocHom F G H).reparam ≫
        (wkLeft F (wkLeft G η)).reparam ≫ (assocInv F G H').reparam
    simp only [wkLeft_reparam, assocHom_reparam, assocInv_reparam]
    monoidal
  id_whiskerRight := by
    intro a b c F G
    apply CoPara2.ext
    change G.param ◁ 𝟙 F.param = 𝟙 (G.param ⊗ F.param)
    exact MonoidalCategory.whiskerLeft_id _ _
  comp_whiskerRight := by
    intro a b c F₁ F₂ F₃ η θ G
    apply CoPara2.ext
    change G.param ◁ (η.reparam ≫ θ.reparam)
        = G.param ◁ η.reparam ≫ G.param ◁ θ.reparam
    exact MonoidalCategory.whiskerLeft_comp _ _ _
  whiskerRight_id := by
    intro a b F G η
    apply CoPara2.ext
    change 𝟙_ C ◁ η.reparam = (λ_ F.param).hom ≫ η.reparam ≫ (λ_ G.param).inv
    monoidal
  whiskerRight_comp := by
    intro a b c d F F' η G H
    apply CoPara2.ext
    change (G.hcomp H).param ◁ η.reparam =
      (assocInv F G H).reparam ≫
        (wkRight (wkRight η G) H).reparam ≫ (assocHom F' G H).reparam
    simp only [wkRight_reparam, assocHom_reparam, assocInv_reparam]
    monoidal
  whisker_assoc := by
    intro a b c d F G G' η H
    apply CoPara2.ext
    change (wkRight (wkLeft F η) H).reparam =
      (assocHom F G H).reparam ≫
        (wkLeft F (wkRight η H)).reparam ≫ (assocInv F G' H).reparam
    simp only [wkLeft_reparam, wkRight_reparam,
               assocHom_reparam, assocInv_reparam]
    monoidal
  whisker_exchange := by
    intro a b c F G H I η θ
    apply CoPara2.ext
    -- Goal: (wkLeft F θ ≫ wkRight η I).reparam = (wkRight η H ≫ wkLeft G θ).reparam
    -- Unfold ≫ at the 2-cell level (this is `CoPara2.comp`).
    change (wkLeft F θ).reparam ≫ (wkRight η I).reparam
       = (wkRight η H).reparam ≫ (wkLeft G θ).reparam
    simp only [wkLeft_reparam, wkRight_reparam]
    exact (MonoidalCategory.whisker_exchange θ.reparam η.reparam).symm
  pentagon := by
    intro a b c d e F G H I
    apply CoPara2.ext
    change (wkRight (assocHom F G H) I).reparam ≫
        (assocHom F (G.hcomp H) I).reparam ≫
          (wkLeft F (assocHom G H I)).reparam
      = (assocHom (F.hcomp G) H I).reparam ≫
        (assocHom F G (H.hcomp I)).reparam
    simp only [wkLeft_reparam, wkRight_reparam, assocHom_reparam]
    monoidal
  triangle := by
    intro a b c F G
    apply CoPara2.ext
    change (assocHom F (CoPara1.id b) G).reparam ≫
          (wkLeft F (leftUnitorHom G)).reparam
      = (wkRight (rightUnitorHom F) G).reparam
    simp only [wkLeft_reparam, wkRight_reparam, assocHom_reparam,
               leftUnitorHom_reparam, rightUnitorHom_reparam]
    monoidal

/-! ## Specialisation to the cocartesian Kleisli case

The protocol bicategory `ProtBicat T` of
`CatCryptCore.Category.ProtBicat` is, by inspection, the coPara
construction applied to the **cocartesian Kleisli category** `Kl T`
with `⊗ = ⊕` and unit `Empty`.

Specifically, for any `UCMonadBase T`-monad `T`:

| ProtBicat T              | coPara (Kl T)                                |
|--------------------------|----------------------------------------------|
| 0-cells: types           | objects of `Kl T` (= types)                  |
| 1-cells `ProtObj T a b`  | pairs `⟨I, prot : a → T (b ⊕ I)⟩`            |
| 2-cells `ProtMor P Q`    | `σ : Iᴾ → T Iᵠ` with `prot ; (id ⊕ σ) = …`   |
| `hcomp`                  | as in `CoPara1.hcomp` with `⊗ = ⊕`           |
| `hid`                    | `⟨Empty, pure ∘ inl⟩` = `(ρ_ A).inv`         |

The structural 2-cells (`assocHom`, `leftUnitorHom`, `rightUnitorHom`,
`wkLeft`, `wkRight`) all match the bespoke versions modulo unfolding
of `α`, `λ`, `ρ` for the cocartesian monoidal structure on `Kl T`.

The data-level bijection below makes the correspondence of 1-cells explicit. -/

/-! ### Data-level bijection

The data of a 1-cell `UCMonad.ProtObj T hon out` is a parameter type with a Kleisli
arrow `hon → T (out ⊕ iface)`, the data of a 1-cell `CoPara1 ⟨hon⟩ ⟨out⟩` over `Kl T`
with `⊗ = ⊕`. The structure `KlCoPara1` records this data, with the two round-trip
identities. -/

namespace KleisliComparison

variable {T : Type → Type} [Monad T]

/-- A coPara-style description of a protocol: a parameter (interface)
    type plus a Kleisli arrow `hon → T (out ⊕ iface)`. This is
    *exactly* `UCMonad.ProtObj T hon out` — we restate the structure to
    make the coPara correspondence explicit. -/
structure KlCoPara1 (hon out : Type) where
  /-- The interface (parameter) type. -/
  iface : Type
  /-- The protocol map. -/
  proc  : hon → T (out ⊕ iface)

/-- Forward direction of the bijection: any `ProtObj` is a `KlCoPara1`. -/
@[simps]
def ofProtObj {hon out : Type} (P : UCMonad.ProtObj T hon out) :
    KlCoPara1 (T := T) hon out where
  iface := P.iface
  proc  := P.prot

/-- Backward direction. -/
@[simps]
def toProtObj {hon out : Type} (P : KlCoPara1 (T := T) hon out) :
    UCMonad.ProtObj T hon out where
  iface := P.iface
  prot  := P.proc

/-- Round-trip identity, forward then back. -/
theorem ofProtObj_toProtObj {hon out : Type}
    (P : UCMonad.ProtObj T hon out) : toProtObj (ofProtObj P) = P := rfl

/-- Round-trip identity, back then forward. -/
theorem toProtObj_ofProtObj {hon out : Type}
    (P : KlCoPara1 (T := T) hon out) : ofProtObj (toProtObj P) = P := rfl

end KleisliComparison

/-! ### Correspondence of the structure

Under `⊗ = ⊕` and `𝟙_ = Empty`, `KlCoPara1 hon out` is `CoPara1 ⟨hon⟩ ⟨out⟩`:

* `param` ↔ `iface`
* `proc : hon ⟶_{Kl T} out ⊕ iface` ↔ `prot : hon → T (out ⊕ iface)`

`UCMonad.ProtObj.hcomp` is `CoPara1.hcomp` with the cocartesian associator
`⟨I₁ ⊕ I₂⟩ → I₂ ⊕ I₁` in place of `α_`, and the structural 2-cells `leftUnitor`,
`rightUnitor`, `assocHom`, `wkLeft`, `wkRight` and the laws `pentagon`, `triangle` of
`CatCryptCore.Category.ProtBicat` are the generic ones above under this unfolding. -/

end CatCrypt.Category
