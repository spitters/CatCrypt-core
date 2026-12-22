/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatCryptCore.Crypto.Category.CoPara

/-!
# The tensor of backdoored morphisms

The 1-cells of the coPara bicategory of a braided monoidal category have a tensor: two cells
run in parallel and their parameters are collected by the middle-four map. The interchange of
this tensor with the horizontal composite holds up to an invertible 2-cell, the middle-four map
on the parameters; this is the reason the backdoored category of Farshim, Karvonen, Knispel,
Kohlweiss and Wadler is a quotient by invertible reparametrisations.

## Main definitions

* `CoPara1.ofHom`: a morphism of the base as a 1-cell with the unit as parameter.
* `CoPara1.isoMk`: an invertible 2-cell from an isomorphism of parameters along which the
  parametric maps agree.
* `CoPara1.ofHomCompIso`, `CoPara1.ofHomTensorIso`: the embedding of the base respects
  composition and tensor up to invertible 2-cells.
* `CoPara1.tensor`: the tensor of two 1-cells.
* `CoPara1.tensorRes`: the tensor of two 1-cells out of the unit, as a 1-cell out of the unit.
* `CoPara1.tensorIsoCongr`: the tensor respects invertible 2-cells.
* `CoPara1.hcompTensorIso`: interchange of tensor and horizontal composite.

## Main results

* `CoPara1.ofHom_id`: the embedding of the base preserves identities.
* `CoPara1.hcompTensor_coherence`: the braided coherence square behind the interchange.

## References

* P. Farshim, M. Karvonen, F. Knispel, M. Kohlweiss, P. Wadler, *UC, Categorically*,
  arXiv 2608.04521, Section III-A, equations (II.1) and (III.1).
* M. Capucci, B. Gavranović, J. Hedges, E. F. Rischel, *Towards foundations of categorical
  cybernetics*, ACT 2021.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace CatCrypt.Category

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CoPara1

/-- A morphism of the base as a 1-cell with the unit as parameter. -/
@[simps]
def ofHom {A B : C} (f : A ⟶ B) : CoPara1 (CoParaObj.mk A) (CoParaObj.mk B) where
  param := 𝟙_ C
  proc := f ≫ (ρ_ B).inv

/-- The 1-cell of an identity is the identity 1-cell. -/
theorem ofHom_id (A : C) : ofHom (𝟙 A) = CoPara1.id (CoParaObj.mk A) := by
  simp [ofHom, CoPara1.id]

/-- The 1-cell of a composite is the horizontal composite of the 1-cells, up to the unitor of
the parameter. -/
def ofHomCompIso {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    ofHom (f ≫ g) ≅ (ofHom f).hcomp (ofHom g) where
  hom := ⟨(λ_ (𝟙_ C)).inv, by dsimp [CoPara1.hcomp, ofHom]; monoidal⟩
  inv := ⟨(λ_ (𝟙_ C)).hom, by dsimp [CoPara1.hcomp, ofHom]; monoidal⟩
  hom_inv_id := CoPara2.ext (Iso.inv_hom_id _)
  inv_hom_id := CoPara2.ext (Iso.hom_inv_id _)

/-- A 2-cell `η : F ⇒ G` and a right inverse `r` of its reparametrisation satisfy the
square of a 2-cell `G ⇒ F` with reparametrisation `r`. -/
theorem comm_of_reparam_inv {A B : CoParaObj C} {F G : CoPara1 A B} (η : CoPara2 F G)
    (r : G.param ⟶ F.param) (h : η.reparam ≫ r = 𝟙 _) : G.proc ≫ B.out ◁ r = F.proc := by
  rw [← η.comm, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- An invertible 2-cell from an isomorphism of parameters along which the parametric maps
agree. -/
def isoMk {A B : CoParaObj C} {F G : CoPara1 A B} (e : F.param ≅ G.param)
    (h : F.proc ≫ B.out ◁ e.hom = G.proc) : F ≅ G where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, comm_of_reparam_inv ⟨e.hom, h⟩ e.inv e.hom_inv_id⟩
  hom_inv_id := CoPara2.ext e.hom_inv_id
  inv_hom_id := CoPara2.ext e.inv_hom_id

variable [BraidedCategory C]

/-- The tensor of backdoored morphisms (Section III-A): the two cells in parallel, with the
parameters collected by the middle-four map. -/
@[simps]
def tensor {A₁ B₁ A₂ B₂ : CoParaObj C} (F : CoPara1 A₁ B₁) (G : CoPara1 A₂ B₂) :
    CoPara1 (CoParaObj.mk (A₁.out ⊗ A₂.out)) (CoParaObj.mk (B₁.out ⊗ B₂.out)) where
  param := F.param ⊗ G.param
  proc := (F.proc ⊗ₘ G.proc) ≫ tensorμ B₁.out F.param B₂.out G.param

/-- The tensor of two 1-cells out of the unit, as a 1-cell out of the unit. -/
@[simps]
def tensorRes {X₁ X₂ : CoParaObj C} (r₁ : CoPara1 (CoParaObj.mk (𝟙_ C)) X₁)
    (r₂ : CoPara1 (CoParaObj.mk (𝟙_ C)) X₂) :
    CoPara1 (CoParaObj.mk (𝟙_ C)) (CoParaObj.mk (X₁.out ⊗ X₂.out)) where
  param := r₁.param ⊗ r₂.param
  proc := (λ_ (𝟙_ C)).inv ≫ (r₁.tensor r₂).proc

/-- A pair of 2-cells gives a 2-cell between the tensors. -/
def tensorMap {A₁ B₁ A₂ B₂ : CoParaObj C} {F F' : CoPara1 A₁ B₁} {G G' : CoPara1 A₂ B₂}
    (η : CoPara2 F F') (θ : CoPara2 G G') : CoPara2 (F.tensor G) (F'.tensor G') where
  reparam := η.reparam ⊗ₘ θ.reparam
  comm := by
    have key := tensorμ_natural (𝟙 B₁.out) η.reparam (𝟙 B₂.out) θ.reparam
    rw [id_tensorHom, id_tensorHom, id_tensorHom_id, id_tensorHom] at key
    erw [tensor_proc, tensor_proc, Category.assoc, ← key, tensorHom_comp_tensorHom_assoc,
      η.comm, θ.comm]
    rfl

/-- The tensor respects invertible 2-cells. -/
def tensorIsoCongr {A₁ B₁ A₂ B₂ : CoParaObj C} {F F' : CoPara1 A₁ B₁} {G G' : CoPara1 A₂ B₂}
    (e₁ : F ≅ F') (e₂ : G ≅ G') : F.tensor G ≅ F'.tensor G' where
  hom := tensorMap e₁.hom e₂.hom
  inv := tensorMap e₁.inv e₂.inv
  hom_inv_id := by
    apply CoPara2.ext
    change (e₁.hom.reparam ⊗ₘ e₂.hom.reparam) ≫ (e₁.inv.reparam ⊗ₘ e₂.inv.reparam) = 𝟙 _
    have h₁ : e₁.hom.reparam ≫ e₁.inv.reparam = 𝟙 _ := congrArg CoPara2.reparam e₁.hom_inv_id
    have h₂ : e₂.hom.reparam ≫ e₂.inv.reparam = 𝟙 _ := congrArg CoPara2.reparam e₂.hom_inv_id
    rw [tensorHom_comp_tensorHom, h₁, h₂, id_tensorHom_id]
  inv_hom_id := by
    apply CoPara2.ext
    change (e₁.inv.reparam ⊗ₘ e₂.inv.reparam) ≫ (e₁.hom.reparam ⊗ₘ e₂.hom.reparam) = 𝟙 _
    have h₁ : e₁.inv.reparam ≫ e₁.hom.reparam = 𝟙 _ := congrArg CoPara2.reparam e₁.inv_hom_id
    have h₂ : e₂.inv.reparam ≫ e₂.hom.reparam = 𝟙 _ := congrArg CoPara2.reparam e₂.inv_hom_id
    rw [tensorHom_comp_tensorHom, h₁, h₂, id_tensorHom_id]

/-- The braided coherence square behind `hcompTensorHom`: collecting the parameters of two
horizontal composites in parallel and reparametrising by `tensorδ` agrees with the
middle-four map of the composite parameters. -/
theorem hcompTensor_coherence (D₁ Q₁ P₁ D₂ Q₂ P₂ : C) :
    tensorμ (D₁ ⊗ Q₁) P₁ (D₂ ⊗ Q₂) P₂ ≫ tensorμ D₁ Q₁ D₂ Q₂ ▷ (P₁ ⊗ P₂) ≫
      (α_ (D₁ ⊗ D₂) (Q₁ ⊗ Q₂) (P₁ ⊗ P₂)).hom ≫ (D₁ ⊗ D₂) ◁ tensorδ Q₁ P₁ Q₂ P₂ =
    ((α_ D₁ Q₁ P₁).hom ⊗ₘ (α_ D₂ Q₂ P₂).hom) ≫ tensorμ D₁ (Q₁ ⊗ P₁) D₂ (Q₂ ⊗ P₂) := by
  calc tensorμ (D₁ ⊗ Q₁) P₁ (D₂ ⊗ Q₂) P₂ ≫ tensorμ D₁ Q₁ D₂ Q₂ ▷ (P₁ ⊗ P₂) ≫
        (α_ (D₁ ⊗ D₂) (Q₁ ⊗ Q₂) (P₁ ⊗ P₂)).hom ≫ (D₁ ⊗ D₂) ◁ tensorδ Q₁ P₁ Q₂ P₂
    _ = 𝟙 (((D₁ ⊗ Q₁) ⊗ P₁) ⊗ ((D₂ ⊗ Q₂) ⊗ P₂)) ⊗≫
          (D₁ ⊗ Q₁) ◁ ((β_ P₁ D₂).hom ▷ (Q₂ ⊗ P₂)) ⊗≫
          ((D₁ ⊗ (Q₁ ⊗ D₂)) ◁ ((β_ P₁ Q₂).hom ▷ P₂) ≫
            (D₁ ◁ (β_ Q₁ D₂).hom) ▷ ((Q₂ ⊗ P₁) ⊗ P₂)) ⊗≫
          (D₁ ⊗ (D₂ ⊗ Q₁)) ◁ ((β_ P₁ Q₂).inv ▷ P₂) ⊗≫
          𝟙 ((D₁ ⊗ D₂) ⊗ ((Q₁ ⊗ P₁) ⊗ (Q₂ ⊗ P₂))) := by
        simp only [tensorμ, tensorδ, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 (((D₁ ⊗ Q₁) ⊗ P₁) ⊗ ((D₂ ⊗ Q₂) ⊗ P₂)) ⊗≫
          (D₁ ⊗ Q₁) ◁ ((β_ P₁ D₂).hom ▷ (Q₂ ⊗ P₂)) ⊗≫
          (D₁ ◁ (β_ Q₁ D₂).hom) ▷ ((P₁ ⊗ Q₂) ⊗ P₂) ⊗≫
          ((D₁ ⊗ (D₂ ⊗ Q₁)) ◁ ((β_ P₁ Q₂).hom ▷ P₂) ≫
            (D₁ ⊗ (D₂ ⊗ Q₁)) ◁ ((β_ P₁ Q₂).inv ▷ P₂)) ⊗≫
          𝟙 ((D₁ ⊗ D₂) ⊗ ((Q₁ ⊗ P₁) ⊗ (Q₂ ⊗ P₂))) := by
        rw [whisker_exchange]
        monoidal
    _ = ((α_ D₁ Q₁ P₁).hom ⊗ₘ (α_ D₂ Q₂ P₂).hom) ≫ tensorμ D₁ (Q₁ ⊗ P₁) D₂ (Q₂ ⊗ P₂) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id,
          id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]
        monoidal

/-- The middle-four reparametrisation from the composite of two tensors to the tensor of the
two composites. -/
def hcompTensorHom {A₁ B₁ D₁ A₂ B₂ D₂ : CoParaObj C} (F₁ : CoPara1 A₁ B₁) (G₁ : CoPara1 B₁ D₁)
    (F₂ : CoPara1 A₂ B₂) (G₂ : CoPara1 B₂ D₂) :
    CoPara2 ((F₁.tensor F₂).hcomp (G₁.tensor G₂)) ((F₁.hcomp G₁).tensor (F₂.hcomp G₂)) where
  reparam := tensorδ G₁.param F₁.param G₂.param F₂.param
  comm := by
    unfold hcomp tensor
    dsimp only
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, comp_whiskerRight]
    congr 1
    have hn := tensorμ_natural G₁.proc (𝟙 F₁.param) G₂.proc (𝟙 F₂.param)
    simp only [tensorHom_id, id_whiskerRight] at hn
    rw [← reassoc_of% hn]
    congr 1
    exact hcompTensor_coherence _ _ _ _ _ _

/-- The inverse of the middle-four reparametrisation. -/
def hcompTensorInv {A₁ B₁ D₁ A₂ B₂ D₂ : CoParaObj C} (F₁ : CoPara1 A₁ B₁) (G₁ : CoPara1 B₁ D₁)
    (F₂ : CoPara1 A₂ B₂) (G₂ : CoPara1 B₂ D₂) :
    CoPara2 ((F₁.hcomp G₁).tensor (F₂.hcomp G₂)) ((F₁.tensor F₂).hcomp (G₁.tensor G₂)) where
  reparam := tensorμ G₁.param F₁.param G₂.param F₂.param
  comm := by
    exact comm_of_reparam_inv (hcompTensorHom F₁ G₁ F₂ G₂) _ (tensorδ_tensorμ _ _ _ _)

/-- Interchange of the tensor and the horizontal composite, up to the middle-four
reparametrisation (equation (II.1) in the quotient (III.1)). -/
def hcompTensorIso {A₁ B₁ D₁ A₂ B₂ D₂ : CoParaObj C} (F₁ : CoPara1 A₁ B₁) (G₁ : CoPara1 B₁ D₁)
    (F₂ : CoPara1 A₂ B₂) (G₂ : CoPara1 B₂ D₂) :
    (F₁.tensor F₂).hcomp (G₁.tensor G₂) ≅ (F₁.hcomp G₁).tensor (F₂.hcomp G₂) where
  hom := hcompTensorHom F₁ G₁ F₂ G₂
  inv := hcompTensorInv F₁ G₁ F₂ G₂
  hom_inv_id := CoPara2.ext (tensorδ_tensorμ _ _ _ _)
  inv_hom_id := CoPara2.ext (tensorμ_tensorδ _ _ _ _)

/-- The 1-cell of a tensor of morphisms is the tensor of the 1-cells, up to the unitor of the
parameter. -/
def ofHomTensorIso {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    ofHom (f ⊗ₘ g) ≅ (ofHom f).tensor (ofHom g) where
  hom := ⟨(λ_ (𝟙_ C)).inv, by
    dsimp [ofHom, tensor, tensorμ]
    simp only [braiding_tensorUnit_left]
    monoidal⟩
  inv := ⟨(λ_ (𝟙_ C)).hom, by
    dsimp [ofHom, tensor, tensorμ]
    simp only [braiding_tensorUnit_left]
    monoidal⟩
  hom_inv_id := CoPara2.ext (Iso.inv_hom_id _)
  inv_hom_id := CoPara2.ext (Iso.hom_inv_id _)

end CoPara1

end CatCrypt.Category
