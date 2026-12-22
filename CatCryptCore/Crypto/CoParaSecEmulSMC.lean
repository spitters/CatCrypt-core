/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Category.HoCat
public import CatCryptCore.Crypto.CoParaSecEmul

/-!
# Resources and secure emulations over a symmetric monoidal category

The backdoored category of a symmetric monoidal category `C` is the category of 1-cells of its
coPara bicategory up to invertible 2-cells; it inherits a symmetric monoidal structure, and `C`
embeds in it. Its hom-sets carry the distance of representatives, the infimum of the grades of
approximate 2-cells. Resources over an object `A` (1-cells out of `A`) and secure emulations at
grade `0` form a category, and isomorphic bases give equivalent categories. Over the tensor unit,
for a distance whose grade-`0` emulations of resources are closed under the tensor (a
tensor-stable distance, or any distance when the unit is initial), the category is symmetric
monoidal (Theorem III.11 of Farshim, Karvonen, Knispel, Kohlweiss and Wadler); the graded form is
a distance on the morphisms of the backdoored category that composition and tensor increase at
most to the sum.

## Main definitions

* `BdC C`: the backdoored category of `C`; `coParaHoEmbed`, the embedding of `C`.
* `bdCTensorHom`, `bdCMonoidalStruct`: the tensor of classes and the structure maps, images of
  those of `C`.
* `coPara2εDist d`, `bdCDist d`: the distance of 1-cells and of their classes.
* `ResourceC d A`, `SecEmulHomC`, `SecEmHomC`: resources over `A`, secure emulation by a
  class, and the morphisms of resources.
* `secEmulDistC`: the graded hom-distance.
* `resCRestrict g`, `resCBaseEquiv e`: restriction of resources along a morphism of bases, and
  the equivalence for an isomorphism of bases.

## Main results

* `bdCMonoidal`, `bdCSymmetric`: the backdoored category is symmetric monoidal (Section III-A).
* `resCCategory`, `resCMonoidal`, `resCSymmetric`: Theorem III.11 at grade `0`.
* `secEmulDistC_comp`, `secEmulDistC_tensor`: Theorem III.11, graded.
* `bdCDist_self`, `bdCDist_triangle`: the distance of the backdoored category is a Lawvere
  distance.
* `secEmulDistC_homMk`: the graded hom-distance of a class is a distance of the backdoored
  category.
* `SecEmulC.of_homMk_eq`, `SecEmulC.conj`: secure emulation depends only on classes, and is
  preserved by conjugation with morphisms of `C`.

## References

* P. Farshim, M. Karvonen, F. Knispel, M. Kohlweiss, P. Wadler, *UC, Categorically*,
  arXiv 2608.04521, Section III-A and Theorem III.11.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open CategoryTheory MonoidalCategory CatCrypt.Category

namespace CatCrypt.Crypto

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The backdoored category of a monoidal category (Section III-A, `C_bd`): the objects of
`C`, and backdoored morphisms `A ⟶ B ⊗ P` up to an invertible reparametrisation of `P`. -/
abbrev BdC (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type u := HoCat (CoParaObj C)

/-- The embedding of the base in its backdoored category: a morphism with the unit as
backdoor. -/
noncomputable def coParaHoEmbed : C ⥤ BdC C where
  obj A := HoCat.of (CoParaObj.mk A)
  map f := HoCat.homMk (CoPara1.ofHom f)
  map_id A := by
    rw [CoPara1.ofHom_id]
    rfl
  map_comp f g := (HoCat.homMk_eq_iff _ _).2 ⟨CoPara1.ofHomCompIso f g⟩

/-- Two 1-cells related by an isomorphism of parameters have the same class. -/
theorem homMk_eq_of_param_iso {A B : CoParaObj C} {F G : CoPara1 A B} (e : F.param ≅ G.param)
    (h : F.proc ≫ B.out ◁ e.hom = G.proc) :
    HoCat.homMk (B := CoParaObj C) F = HoCat.homMk (B := CoParaObj C) G :=
  (HoCat.homMk_eq_iff _ _).2 ⟨CoPara1.isoMk e h⟩

/-- Induction over the morphisms of the backdoored category: every morphism is a class. -/
theorem bdC_induction {X Y : BdC C} {p : (X ⟶ Y) → Prop}
    (h : ∀ F : X.as ⟶ Y.as, p (HoCat.homMk F)) (φ : X ⟶ Y) : p φ :=
  Quotient.inductionOn φ h

/-- The distance of two parallel 1-cells: the infimum of the grades of approximate 2-cells from
the first to the second. -/
noncomputable def coPara2εDist (d : HomDist C) {A B : CoParaObj C} (F G : CoPara1 A B) :
    ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : Nonempty (CoPara2ε d F G ε)), ε

/-- The distance of two 1-cells is at most the grade of an approximate 2-cell. -/
theorem coPara2εDist_le {d : HomDist C} {A B : CoParaObj C} {F G : CoPara1 A B} {ε : ℝ≥0∞}
    (η : CoPara2ε d F G ε) : coPara2εDist d F G ≤ ε :=
  iInf₂_le ε ⟨η⟩

/-- A 2-cell into the first 1-cell and a 2-cell out of the second do not increase the
distance. -/
theorem coPara2εDist_mono {d : HomDist C} {A B : CoParaObj C} {F F' G G' : CoPara1 A B}
    (eF : CoPara2 F' F) (eG : CoPara2 G G') : coPara2εDist d F' G' ≤ coPara2εDist d F G :=
  le_iInf₂ fun _ ⟨η⟩ => coPara2εDist_le ((CoPara2ε.cellComp eF η).compCell eG)

/-- Invertible 2-cells do not change the distance of two 1-cells. -/
theorem coPara2εDist_congr {d : HomDist C} {A B : CoParaObj C} {F F' G G' : CoPara1 A B}
    (eF : F ≅ F') (eG : G ≅ G') : coPara2εDist d F G = coPara2εDist d F' G' :=
  le_antisymm (coPara2εDist_mono eF.hom eG.inv) (coPara2εDist_mono eF.inv eG.hom)

/-- A 1-cell is at distance `0` from itself. -/
theorem coPara2εDist_self {d : HomDist C} {A B : CoParaObj C} (F : CoPara1 A B) :
    coPara2εDist d F F = 0 :=
  nonpos_iff_eq_zero.1 (coPara2εDist_le (CoPara2.toApprox (Iso.refl F).hom))

/-- The triangle inequality for the distance of 1-cells. -/
theorem coPara2εDist_triangle {d : HomDist C} {A B : CoParaObj C} (F G H : CoPara1 A B) :
    coPara2εDist d F H ≤ coPara2εDist d F G + coPara2εDist d G H := by
  simp only [coPara2εDist, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun ε₂ h₂ => le_iInf₂ fun ε₁ h₁ =>
    iInf₂_le (ε₁ + ε₂) ⟨h₁.some.vcomp h₂.some⟩

/-- The Lawvere distance on the morphisms of the backdoored category: the distance of
representatives, the infimum of the grades of approximate 2-cells between them. -/
noncomputable def bdCDist (d : HomDist C) {X Y : BdC C} (φ ψ : X ⟶ Y) : ℝ≥0∞ :=
  Quotient.liftOn₂ (s₁ := isIsomorphicSetoid (X.as ⟶ Y.as))
    (s₂ := isIsomorphicSetoid (X.as ⟶ Y.as)) φ ψ (coPara2εDist d)
    (fun _ _ _ _ h₁ h₂ => coPara2εDist_congr h₁.some h₂.some)

/-- Unfolding lemma of `bdCDist`: the distance of two classes is the distance of
representatives. -/
theorem bdCDist_homMk (d : HomDist C) {A B : CoParaObj C} (F G : CoPara1 A B) :
    bdCDist d (HoCat.homMk F) (HoCat.homMk G) = coPara2εDist d F G :=
  rfl

/-- A class is at distance `0` from itself. -/
theorem bdCDist_self (d : HomDist C) {X Y : BdC C} (φ : X ⟶ Y) : bdCDist d φ φ = 0 := by
  induction φ using bdC_induction with | h F => exact coPara2εDist_self F

/-- The triangle inequality for the distance of the backdoored category. -/
theorem bdCDist_triangle (d : HomDist C) {X Y : BdC C} (φ ψ χ : X ⟶ Y) :
    bdCDist d φ χ ≤ bdCDist d φ ψ + bdCDist d ψ χ := by
  induction φ using bdC_induction with | h F => ?_
  induction ψ using bdC_induction with | h G => ?_
  induction χ using bdC_induction with | h H => ?_
  exact coPara2εDist_triangle F G H

/-- A parametric map followed by the 1-cell of `b` and the unitor of its parameter is the map
followed by `b` on the output. -/
theorem proc_hcomp_ofHom {A B B' P Q : C} (p : A ⟶ B ⊗ P) (b : B ⟶ B') (e : P ≅ Q) :
    (p ≫ (b ≫ (ρ_ B').inv) ▷ P ≫ (α_ B' (𝟙_ C) P).hom) ≫ B' ◁ ((λ_ P).hom ≫ e.hom) =
      p ≫ (b ⊗ₘ e.hom) := by
  simp only [Category.assoc]
  congr 1
  rw [tensorHom_def]
  monoidal

/-- The 1-cell of `a` followed by a parametric map `q`, with the unitor of the parameter, is `a`
followed by `q`. -/
theorem ofHom_hcomp_proc {A A' B Q : C} (a : A ⟶ A') (q : A' ⟶ B ⊗ Q) :
    ((a ≫ (ρ_ A').inv) ≫ q ▷ 𝟙_ C ≫ (α_ B Q (𝟙_ C)).hom) ≫ B ◁ (ρ_ Q).hom = a ≫ q := by
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]
  congr 2
  monoidal

/-- A 1-cell `F` followed by the 1-cell of `b` is the 1-cell `G` when `F` followed by `b` and a
reparametrisation `e` is `G`. -/
def hcompOfHomIso {A : CoParaObj C} {B B' : C} {F : CoPara1 A (CoParaObj.mk B)}
    {G : CoPara1 A (CoParaObj.mk B')} (b : B ⟶ B') (e : F.param ≅ G.param)
    (h : F.proc ≫ (b ⊗ₘ e.hom) = G.proc) : F.hcomp (CoPara1.ofHom b) ≅ G :=
  CoPara1.isoMk ((λ_ _) ≪≫ e) ((proc_hcomp_ofHom F.proc b e).trans h)

/-- The class of a 1-cell followed by the image of a morphism of `C`. -/
theorem homMk_comp_embed {A : CoParaObj C} {B B' : C} {F : CoPara1 A (CoParaObj.mk B)}
    {G : CoPara1 A (CoParaObj.mk B')} (b : B ⟶ B') (e : F.param ≅ G.param)
    (h : F.proc ≫ (b ⊗ₘ e.hom) = G.proc) :
    HoCat.homMk (B := CoParaObj C) F ≫ coParaHoEmbed.map b = HoCat.homMk (B := CoParaObj C) G :=
  (HoCat.homMk_eq_iff _ _).2 ⟨hcompOfHomIso b e h⟩

/-- The image of a morphism of `C` followed by the class of a 1-cell `G` is the class of `G`
precomposed with the morphism. -/
theorem embed_comp_homMk {A A' : C} {B : CoParaObj C} (a : A ⟶ A')
    (G : CoPara1 (CoParaObj.mk A') B) :
    coParaHoEmbed.map a ≫ HoCat.homMk (B := CoParaObj C) G =
      HoCat.homMk (B := CoParaObj C) (⟨G.param, a ≫ G.proc⟩ : CoPara1 (CoParaObj.mk A) B) :=
  homMk_eq_of_param_iso (ρ_ _) (ofHom_hcomp_proc a G.proc)

/-- A naturality square in the backdoored category from a square in `C` up to a
reparametrisation. -/
theorem bdC_natural {A A' B B' : C} (F : CoPara1 (CoParaObj.mk A) (CoParaObj.mk B))
    (G : CoPara1 (CoParaObj.mk A') (CoParaObj.mk B')) (a : A ⟶ A') (b : B ⟶ B')
    (e : F.param ≅ G.param) (h : F.proc ≫ (b ⊗ₘ e.hom) = a ≫ G.proc) :
    HoCat.homMk (B := CoParaObj C) F ≫ coParaHoEmbed.map b =
      coParaHoEmbed.map a ≫ HoCat.homMk (B := CoParaObj C) G := by
  rw [embed_comp_homMk]
  exact homMk_comp_embed b e h

section Braided

variable [BraidedCategory C]

/-- The tensor of two classes of backdoored morphisms. -/
noncomputable def bdCTensorHom {X₁ Y₁ X₂ Y₂ : BdC C} (φ : X₁ ⟶ Y₁) (ψ : X₂ ⟶ Y₂) :
    HoCat.of (CoParaObj.mk (X₁.as.out ⊗ X₂.as.out)) ⟶
      HoCat.of (CoParaObj.mk (Y₁.as.out ⊗ Y₂.as.out)) :=
  Quotient.map₂ (fun (f : X₁.as ⟶ Y₁.as) (g : X₂.as ⟶ Y₂.as) => CoPara1.tensor f g)
    (fun (_ _ : X₁.as ⟶ Y₁.as) hf (_ _ : X₂.as ⟶ Y₂.as) hg =>
      ⟨CoPara1.tensorIsoCongr (Nonempty.some hf) (Nonempty.some hg)⟩) φ ψ

/-- The monoidal data of the backdoored category: the tensor of `C` on objects, the tensor of
classes, and the images of the associator and the unitors of `C`. -/
noncomputable instance bdCMonoidalStruct : MonoidalCategoryStruct (BdC C) where
  tensorObj X Y := HoCat.of (CoParaObj.mk (X.as.out ⊗ Y.as.out))
  whiskerLeft X _ _ f := bdCTensorHom (𝟙 X) f
  whiskerRight f Y := bdCTensorHom f (𝟙 Y)
  tensorHom := bdCTensorHom
  tensorUnit := HoCat.of (CoParaObj.mk (𝟙_ C))
  associator X Y Z := coParaHoEmbed.mapIso (α_ X.as.out Y.as.out Z.as.out)
  leftUnitor X := coParaHoEmbed.mapIso (λ_ X.as.out)
  rightUnitor X := coParaHoEmbed.mapIso (ρ_ X.as.out)

/-- The tensor of classes is functorial: the interchange law up to the middle-four
reparametrisation. -/
theorem bdCTensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : BdC C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    bdCTensorHom f₁ f₂ ≫ bdCTensorHom g₁ g₂ = bdCTensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  induction f₁ using bdC_induction with | h F₁ => ?_
  induction f₂ using bdC_induction with | h F₂ => ?_
  induction g₁ using bdC_induction with | h G₁ => ?_
  induction g₂ using bdC_induction with | h G₂ => ?_
  exact (HoCat.homMk_eq_iff _ _).2 ⟨CoPara1.hcompTensorIso F₁ G₁ F₂ G₂⟩

/-- The tensor of the images of two morphisms of `C` is the image of their tensor. -/
theorem bdCTensorHom_embed {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    bdCTensorHom (coParaHoEmbed.map f) (coParaHoEmbed.map g) = coParaHoEmbed.map (f ⊗ₘ g) :=
  ((HoCat.homMk_eq_iff _ _).2 ⟨CoPara1.ofHomTensorIso f g⟩).symm

/-- The image of a right whiskering is the tensor with an identity. -/
theorem embed_whiskerRight {A B : C} (f : A ⟶ B) (Z : C) :
    coParaHoEmbed.map (f ▷ Z) = bdCTensorHom (coParaHoEmbed.map f) (𝟙 (coParaHoEmbed.obj Z)) := by
  rw [← tensorHom_id, ← bdCTensorHom_embed, CategoryTheory.Functor.map_id]

/-- The image of a left whiskering is the tensor with an identity. -/
theorem embed_whiskerLeft (Z : C) {A B : C} (f : A ⟶ B) :
    coParaHoEmbed.map (Z ◁ f) = bdCTensorHom (𝟙 (coParaHoEmbed.obj Z)) (coParaHoEmbed.map f) := by
  rw [← id_tensorHom, ← bdCTensorHom_embed, CategoryTheory.Functor.map_id]

/-- The tensor of two identities of the backdoored category is the identity. -/
theorem bdCTensorHom_id (X Y : BdC C) :
    bdCTensorHom (𝟙 X) (𝟙 Y) = 𝟙 (HoCat.of (CoParaObj.mk (X.as.out ⊗ Y.as.out))) := by
  have h := bdCTensorHom_embed (𝟙 X.as.out) (𝟙 Y.as.out)
  rw [MonoidalCategory.id_tensorHom_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- Associativity of the tensor of parametric maps along the associators of the outputs and of
the parameters. -/
theorem tensor_assoc_proc {A₁ B₁ P₁ A₂ B₂ P₂ A₃ B₃ P₃ : C} (p₁ : A₁ ⟶ B₁ ⊗ P₁)
    (p₂ : A₂ ⟶ B₂ ⊗ P₂) (p₃ : A₃ ⟶ B₃ ⊗ P₃) :
    ((((p₁ ⊗ₘ p₂) ≫ tensorμ B₁ P₁ B₂ P₂) ⊗ₘ p₃) ≫ tensorμ (B₁ ⊗ B₂) (P₁ ⊗ P₂) B₃ P₃) ≫
        ((α_ B₁ B₂ B₃).hom ⊗ₘ (α_ P₁ P₂ P₃).hom) =
      (α_ A₁ A₂ A₃).hom ≫
        ((p₁ ⊗ₘ ((p₂ ⊗ₘ p₃) ≫ tensorμ B₂ P₂ B₃ P₃)) ≫ tensorμ B₁ P₁ (B₂ ⊗ B₃) (P₂ ⊗ P₃)) := by
  rw [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
  simp only [Category.assoc]
  rw [tensor_associativity, associator_naturality_assoc]

/-- The left unit law of the tensor of parametric maps. -/
theorem tensor_leftUnit_proc {A B P : C} (p : A ⟶ B ⊗ P) :
    (((ρ_ (𝟙_ C)).inv ⊗ₘ p) ≫ tensorμ (𝟙_ C) (𝟙_ C) B P) ≫ ((λ_ B).hom ⊗ₘ (λ_ P).hom) =
      (λ_ A).hom ≫ p := by
  have hu : (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by monoidal
  rw [hu, tensorHom_def']
  simp only [Category.assoc]
  rw [← tensor_left_unitality, leftUnitor_naturality]

/-- The right unit law of the tensor of parametric maps. -/
theorem tensor_rightUnit_proc {A B P : C} (p : A ⟶ B ⊗ P) :
    ((p ⊗ₘ (ρ_ (𝟙_ C)).inv) ≫ tensorμ B P (𝟙_ C) (𝟙_ C)) ≫ ((ρ_ B).hom ⊗ₘ (ρ_ P).hom) =
      (ρ_ A).hom ≫ p := by
  have hu : (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by monoidal
  rw [hu, tensorHom_def]
  simp only [Category.assoc]
  rw [← tensor_right_unitality, rightUnitor_naturality]

/-- Naturality of the associator in the backdoored category. -/
theorem bdC_associator_natural {X₁ X₂ X₃ Y₁ Y₂ Y₃ : BdC C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    bdCTensorHom (bdCTensorHom f₁ f₂) f₃ ≫
        coParaHoEmbed.map (α_ Y₁.as.out Y₂.as.out Y₃.as.out).hom =
      coParaHoEmbed.map (α_ X₁.as.out X₂.as.out X₃.as.out).hom ≫
        bdCTensorHom f₁ (bdCTensorHom f₂ f₃) := by
  induction f₁ using bdC_induction with | h F₁ => ?_
  induction f₂ using bdC_induction with | h F₂ => ?_
  induction f₃ using bdC_induction with | h F₃ => ?_
  exact bdC_natural ((F₁.tensor F₂).tensor F₃) (F₁.tensor (F₂.tensor F₃)) _ _
    (α_ F₁.param F₂.param F₃.param) (tensor_assoc_proc F₁.proc F₂.proc F₃.proc)

/-- Naturality of the left unitor in the backdoored category. -/
theorem bdC_leftUnitor_natural {X Y : BdC C} (f : X ⟶ Y) :
    bdCTensorHom (𝟙 (HoCat.of (CoParaObj.mk (𝟙_ C)))) f ≫
        coParaHoEmbed.map (λ_ Y.as.out).hom =
      coParaHoEmbed.map (λ_ X.as.out).hom ≫ f := by
  induction f using bdC_induction with | h F => ?_
  exact bdC_natural ((CoPara1.id (CoParaObj.mk (𝟙_ C))).tensor F) F _ _ (λ_ F.param)
    (tensor_leftUnit_proc F.proc)

/-- Naturality of the right unitor in the backdoored category. -/
theorem bdC_rightUnitor_natural {X Y : BdC C} (f : X ⟶ Y) :
    bdCTensorHom f (𝟙 (HoCat.of (CoParaObj.mk (𝟙_ C)))) ≫
        coParaHoEmbed.map (ρ_ Y.as.out).hom =
      coParaHoEmbed.map (ρ_ X.as.out).hom ≫ f := by
  induction f using bdC_induction with | h F => ?_
  exact bdC_natural (F.tensor (CoPara1.id (CoParaObj.mk (𝟙_ C)))) F _ _ (ρ_ F.param)
    (tensor_rightUnit_proc F.proc)

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- Section III-A: the backdoored category of a symmetric monoidal category is monoidal. -/
noncomputable instance bdCMonoidal : MonoidalCategory (BdC C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => bdCTensorHom_id X Y)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => bdCTensorHom_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => bdC_associator_natural f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => bdC_leftUnitor_natural f)
    (rightUnitor_naturality := fun f => bdC_rightUnitor_natural f)
    (pentagon := fun W X Y Z => by
      have h := congrArg (coParaHoEmbed (C := C)).map
        (MonoidalCategory.pentagon W.as.out X.as.out Y.as.out Z.as.out)
      simp only [CategoryTheory.Functor.map_comp, embed_whiskerRight, embed_whiskerLeft] at h
      exact h)
    (triangle := fun X Y => by
      have h := congrArg (coParaHoEmbed (C := C)).map (MonoidalCategory.triangle X.as.out Y.as.out)
      simp only [CategoryTheory.Functor.map_comp, embed_whiskerRight, embed_whiskerLeft] at h
      exact h)

/-- The middle-four map commutes with the braidings of a symmetric monoidal category. -/
theorem tensorμ_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
  calc tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom)
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂) ⊗≫
          (Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom ⊗≫ 𝟙 _ := by
        simp only [tensorμ, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ (β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂) ⊗≫
          (Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom ⊗≫ Y₁ ◁ ((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ X₂ ⊗≫ 𝟙 _ := by
        rw [SymmetricCategory.symmetry, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        monoidal
    _ = (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
        rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_left_hom]
        simp only [tensorμ]
        monoidal

/-- The symmetry law of the tensor of parametric maps. -/
theorem tensor_braid_proc {A₁ B₁ P₁ A₂ B₂ P₂ : C} (p₁ : A₁ ⟶ B₁ ⊗ P₁) (p₂ : A₂ ⟶ B₂ ⊗ P₂) :
    ((p₁ ⊗ₘ p₂) ≫ tensorμ B₁ P₁ B₂ P₂) ≫ ((β_ B₁ B₂).hom ⊗ₘ (β_ P₁ P₂).hom) =
      (β_ A₁ A₂).hom ≫ ((p₂ ⊗ₘ p₁) ≫ tensorμ B₂ P₂ B₁ P₁) := by
  rw [Category.assoc, tensorμ_braiding, BraidedCategory.braiding_naturality_assoc]

/-- Naturality of the braiding in the backdoored category. -/
theorem bdC_braiding_natural {X₁ X₂ Y₁ Y₂ : BdC C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    bdCTensorHom f₁ f₂ ≫ coParaHoEmbed.map (β_ Y₁.as.out Y₂.as.out).hom =
      coParaHoEmbed.map (β_ X₁.as.out X₂.as.out).hom ≫ bdCTensorHom f₂ f₁ := by
  induction f₁ using bdC_induction with | h F₁ => ?_
  induction f₂ using bdC_induction with | h F₂ => ?_
  exact bdC_natural (F₁.tensor F₂) (F₂.tensor F₁) _ _ (β_ F₁.param F₂.param)
    (tensor_braid_proc F₁.proc F₂.proc)

/-- The braiding of the backdoored category is the image of the braiding of `C`. -/
noncomputable instance bdCBraided : BraidedCategory (BdC C) where
  braiding X Y := coParaHoEmbed.mapIso (β_ X.as.out Y.as.out)
  braiding_naturality_right X _ _ f := bdC_braiding_natural (𝟙 X) f
  braiding_naturality_left f Z := bdC_braiding_natural f (𝟙 Z)
  hexagon_forward X Y Z := by
    have h := congrArg (coParaHoEmbed (C := C)).map
      (BraidedCategory.hexagon_forward X.as.out Y.as.out Z.as.out)
    simp only [CategoryTheory.Functor.map_comp, embed_whiskerRight, embed_whiskerLeft] at h
    exact h
  hexagon_reverse X Y Z := by
    have h := congrArg (coParaHoEmbed (C := C)).map
      (BraidedCategory.hexagon_reverse X.as.out Y.as.out Z.as.out)
    simp only [CategoryTheory.Functor.map_comp, embed_whiskerRight, embed_whiskerLeft] at h
    exact h

/-- Section III-A: the backdoored category of a symmetric monoidal category is symmetric
monoidal. -/
noncomputable instance bdCSymmetric : SymmetricCategory (BdC C) where
  symmetry X Y := by
    have h := congrArg (coParaHoEmbed (C := C)).map (SymmetricCategory.symmetry X.as.out Y.as.out)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h

end Symmetric

/-! ## Resources -/

/-- A resource over `A` (Definition III.2, with `A` in the place of the unit): an object of `C`
with a 1-cell of the coPara bicategory into it from `A`. The base `A` is the tensor unit unless
given. -/
structure ResourceC (d : HomDist C) (A : CoParaObj C := CoParaObj.mk (𝟙_ C)) where
  /-- The object the resource offers. -/
  carrier : C
  /-- The backdoored state of the resource. -/
  res : CoPara1 A (CoParaObj.mk carrier)

variable {d : HomDist C}

/-- Secure emulation by a class of 1-cells up to `ε`: some representative of `φ` emulates
`s` from `r` up to `ε` (Definition III.4, graded). -/
def SecEmulHomC (d : HomDist C) (ε : ℝ≥0∞) {A X Y : CoParaObj C} (r : CoPara1 A X)
    (φ : HoCat.of X ⟶ HoCat.of Y) (s : CoPara1 A Y) : Prop :=
  ∃ f : X ⟶ Y, HoCat.homMk f = φ ∧ SecEmulC d ε r f s

/-- Secure emulation by the class of a 1-cell is secure emulation by the 1-cell
(Proposition III.6). -/
theorem secEmulHomC_homMk_iff {ε : ℝ≥0∞} {A X Y : CoParaObj C} {r : CoPara1 A X} {f : X ⟶ Y}
    {s : CoPara1 A Y} : SecEmulHomC d ε r (HoCat.homMk f) s ↔ SecEmulC d ε r f s := by
  constructor
  · rintro ⟨f', hf, h⟩
    exact h.congr ⟨Iso.refl _⟩ ((HoCat.homMk_eq_iff _ _).1 hf) ⟨Iso.refl _⟩
  · exact fun h => ⟨f, rfl, h⟩

/-- The identity class emulates every resource from itself at grade `0`. -/
theorem SecEmulHomC.id {A X : CoParaObj C} (r : CoPara1 A X) : SecEmulHomC d 0 r (𝟙 _) r :=
  ⟨CoPara1.id X, rfl, SecEmulC.id d r⟩

/-- Secure emulations by classes compose, with grades adding. -/
theorem SecEmulHomC.comp {ε₁ ε₂ : ℝ≥0∞} {A X Y Z : CoParaObj C} {r : CoPara1 A X}
    {φ : HoCat.of X ⟶ HoCat.of Y} {s : CoPara1 A Y} {ψ : HoCat.of Y ⟶ HoCat.of Z}
    {t : CoPara1 A Z} (h₁ : SecEmulHomC d ε₁ r φ s) (h₂ : SecEmulHomC d ε₂ s ψ t) :
    SecEmulHomC d (ε₁ + ε₂) r (φ ≫ ψ) t := by
  obtain ⟨f, rfl, hf⟩ := h₁
  obtain ⟨g, rfl, hg⟩ := h₂
  exact ⟨f.hcomp g, rfl, hf.comp hg⟩

/-- The image of an isomorphism of `C` is a secure emulation at grade `0` between two resources
whenever the source followed by the isomorphism is the target up to an invertible 2-cell. -/
theorem secEmulHomC_embed {A : CoParaObj C} {X Y : C} {r : CoPara1 A (CoParaObj.mk X)}
    {s : CoPara1 A (CoParaObj.mk Y)} (e : X ⟶ Y)
    (h : Nonempty (r.hcomp (CoPara1.ofHom e) ≅ s)) :
    SecEmulHomC d 0 r (coParaHoEmbed.map e) s :=
  ⟨CoPara1.ofHom e, rfl,
    ((SecEmulC.id d r).whisker (CoPara1.ofHom e)).congr ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ h⟩

/-- A morphism of resources: a class of 1-cells that securely emulates the target from the
source at grade `0`. -/
@[ext]
structure SecEmHomC {A : CoParaObj C} (R S : ResourceC d A) where
  /-- The class of 1-cells. -/
  hom : HoCat.of (CoParaObj.mk R.carrier) ⟶ HoCat.of (CoParaObj.mk S.carrier)
  /-- The class is a secure emulation at grade `0`. -/
  secure : SecEmulHomC d 0 R.res hom S.res

/-- Theorem III.11: resources and secure emulations at grade `0` form a category. -/
noncomputable instance resCCategory {A : CoParaObj C} : Category.{max u v} (ResourceC d A) where
  Hom R S := SecEmHomC R S
  id R := ⟨𝟙 _, SecEmulHomC.id R.res⟩
  comp f g := ⟨f.hom ≫ g.hom, by simpa only [add_zero] using f.secure.comp g.secure⟩
  id_comp f := SecEmHomC.ext (Category.id_comp f.hom)
  comp_id f := SecEmHomC.ext (Category.comp_id f.hom)
  assoc f g h := SecEmHomC.ext (Category.assoc f.hom g.hom h.hom)

/-- The image of an isomorphism of `C` relates the target state back to the source state
whenever it relates the source state to the target state. -/
theorem hcomp_ofHom_inv_iso {A : CoParaObj C} {X Y : C} {r : CoPara1 A (CoParaObj.mk X)}
    {s : CoPara1 A (CoParaObj.mk Y)} (e : X ≅ Y)
    (h : Nonempty (r.hcomp (CoPara1.ofHom e.hom) ≅ s)) :
    Nonempty (s.hcomp (CoPara1.ofHom e.inv) ≅ r) := by
  refine (HoCat.homMk_eq_iff (B := CoParaObj C) _ _).1 ?_
  have h' : HoCat.homMk (B := CoParaObj C) r ≫ coParaHoEmbed.map e.hom =
      HoCat.homMk (B := CoParaObj C) s := (HoCat.homMk_eq_iff _ _).2 h
  have h2 : HoCat.homMk (B := CoParaObj C) (s.hcomp (CoPara1.ofHom e.inv)) =
      (HoCat.homMk (B := CoParaObj C) r ≫ coParaHoEmbed.map e.hom) ≫ coParaHoEmbed.map e.inv := by
    rw [h']
    rfl
  have h3 : coParaHoEmbed.map e.hom ≫ coParaHoEmbed.map e.inv = 𝟙 (coParaHoEmbed.obj X) := by
    rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [h2]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun g => HoCat.homMk (B := CoParaObj C) r ≫ g) h3).trans (Category.comp_id _))

/-- The invertible morphism of resources given by an isomorphism of `C` whose image relates the
two states up to an invertible 2-cell. -/
noncomputable def resIsoOfEmbed {A : CoParaObj C} {R S : ResourceC d A} (e : R.carrier ≅ S.carrier)
    (h : Nonempty (R.res.hcomp (CoPara1.ofHom e.hom) ≅ S.res)) : R ≅ S where
  hom := ⟨coParaHoEmbed.map e.hom, secEmulHomC_embed e.hom h⟩
  inv := ⟨coParaHoEmbed.map e.inv, secEmulHomC_embed e.inv (hcomp_ofHom_inv_iso e h)⟩
  hom_inv_id := SecEmHomC.ext (coParaHoEmbed.mapIso e).hom_inv_id
  inv_hom_id := SecEmHomC.ext (coParaHoEmbed.mapIso e).inv_hom_id

/-- The graded hom-distance: the infimum of the grades at which a class of 1-cells is a secure
emulation. -/
noncomputable def secEmulDistC {A : CoParaObj C} (R S : ResourceC d A)
    (φ : HoCat.of (CoParaObj.mk R.carrier) ⟶ HoCat.of (CoParaObj.mk S.carrier)) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : SecEmulHomC d ε R.res φ S.res), ε

/-- Theorem III.11, graded, sequential part: the hom-distance of a composite is at most the
sum. -/
theorem secEmulDistC_comp {A : CoParaObj C} (R S U : ResourceC d A)
    (φ : HoCat.of (CoParaObj.mk R.carrier) ⟶ HoCat.of (CoParaObj.mk S.carrier))
    (ψ : HoCat.of (CoParaObj.mk S.carrier) ⟶ HoCat.of (CoParaObj.mk U.carrier)) :
    secEmulDistC R U (φ ≫ ψ) ≤ secEmulDistC R S φ + secEmulDistC S U ψ := by
  simp only [secEmulDistC, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun ε₂ h₂ => le_iInf₂ fun ε₁ h₁ => iInf₂_le (ε₁ + ε₂) (h₁.comp h₂)

/-- The hom-distance is at most every grade of a secure emulation. -/
theorem secEmulDistC_le {A : CoParaObj C} {R S : ResourceC d A} {ε : ℝ≥0∞}
    {φ : HoCat.of (CoParaObj.mk R.carrier) ⟶ HoCat.of (CoParaObj.mk S.carrier)}
    (h : SecEmulHomC d ε R.res φ S.res) : secEmulDistC R S φ ≤ ε :=
  iInf₂_le ε h

/-- The hom-distance of the identity is `0`. -/
theorem secEmulDistC_id {A : CoParaObj C} (R : ResourceC d A) : secEmulDistC R R (𝟙 _) = 0 :=
  nonpos_iff_eq_zero.1 (secEmulDistC_le (SecEmulHomC.id R.res))

/-- The hom-distance of the class of a 1-cell is the distance of the backdoored category from the
target to the composite of the source with the class. -/
theorem secEmulDistC_homMk {A : CoParaObj C} (R S : ResourceC d A)
    (f : CoPara1 (CoParaObj.mk R.carrier) (CoParaObj.mk S.carrier)) :
    secEmulDistC R S (HoCat.homMk f) =
      bdCDist d (HoCat.homMk S.res) (HoCat.homMk R.res ≫ HoCat.homMk f) := by
  simp only [secEmulDistC, secEmulHomC_homMk_iff, secEmulC_iff_coPara2ε]
  rfl

/-! ### Change of base -/

/-- A 1-cell precomposed with a morphism of `C` into its source. -/
def _root_.CatCrypt.Category.CoPara1.precomp {A A' B : CoParaObj C} (g : A'.out ⟶ A.out)
    (F : CoPara1 A B) : CoPara1 A' B where
  param := F.param
  proc := g ≫ F.proc

/-- Precomposition along `g` and then along a left inverse `g'` of `g` is the identity. -/
theorem _root_.CatCrypt.Category.CoPara1.precomp_precomp {A A' B : CoParaObj C}
    {g : A'.out ⟶ A.out} {g' : A.out ⟶ A'.out} (h : g' ≫ g = 𝟙 _) (F : CoPara1 A B) :
    (F.precomp g).precomp g' = F := by
  cases F
  simp only [CoPara1.precomp, ← Category.assoc, h, Category.id_comp]

/-- Secure emulation is preserved by precomposing the two resources with a morphism into their
common source, with the same grade. -/
theorem SecEmulC.precomp {ε : ℝ≥0∞} {A A' X Y : CoParaObj C} {r : CoPara1 A X}
    {f : CoPara1 X Y} {s : CoPara1 A Y} (h : SecEmulC d ε r f s) (g : A'.out ⟶ A.out) :
    SecEmulC d ε (r.precomp g) f (s.precomp g) := by
  obtain ⟨η⟩ := secEmulC_iff_coPara2ε.1 h
  refine secEmulC_iff_coPara2ε.2 ⟨⟨η.reparam, ?_⟩⟩
  have e1 : (s.precomp g).proc ≫ Y.out ◁ η.reparam = g ≫ (s.proc ≫ Y.out ◁ η.reparam) :=
    Category.assoc _ _ _
  have e2 : ((r.precomp g).hcomp f).proc = g ≫ (r.hcomp f).proc :=
    Category.assoc _ _ _
  exact (congrArg₂ d.dist e1 e2).trans_le ((d.dist_comp_left_le _ _ _).trans η.dist_le)

/-- Secure emulation by a class is preserved by precomposing the two resources. -/
theorem SecEmulHomC.precomp {ε : ℝ≥0∞} {A A' X Y : CoParaObj C} {r : CoPara1 A X}
    {φ : HoCat.of X ⟶ HoCat.of Y} {s : CoPara1 A Y} (h : SecEmulHomC d ε r φ s)
    (g : A'.out ⟶ A.out) : SecEmulHomC d ε (r.precomp g) φ (s.precomp g) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, h.precomp g⟩

/-- The resource over `A'` obtained by precomposing the state with `g : A'.out ⟶ A.out`. -/
def ResourceC.restrict {A A' : CoParaObj C} (g : A'.out ⟶ A.out) (R : ResourceC d A) :
    ResourceC d A' where
  carrier := R.carrier
  res := R.res.precomp g

/-- The class of a precomposed 1-cell is the image of the morphism followed by the class. -/
theorem homMk_precomp {A A' : C} {B : CoParaObj C} (g : A' ⟶ A)
    (F : CoPara1 (CoParaObj.mk A) B) :
    HoCat.homMk (B := CoParaObj C) (F.precomp (A' := CoParaObj.mk A') g) =
      coParaHoEmbed.map g ≫ HoCat.homMk F :=
  (embed_comp_homMk g F).symm

/-- Secure emulation depends only on the class of the ideal resource and on the class of the
composite of the real resource with the protocol. -/
theorem SecEmulC.of_homMk_eq {ε : ℝ≥0∞} {A X X' Y : CoParaObj C} {r : CoPara1 A X}
    {f : CoPara1 X Y} {s : CoPara1 A Y} {r' : CoPara1 A X'} {f' : CoPara1 X' Y}
    {s' : CoPara1 A Y} (h : SecEmulC d ε r f s)
    (hs : HoCat.homMk (B := CoParaObj C) s = HoCat.homMk s')
    (hrf : HoCat.homMk (B := CoParaObj C) r ≫ HoCat.homMk f =
      HoCat.homMk (B := CoParaObj C) r' ≫ HoCat.homMk f') :
    SecEmulC d ε r' f' s' := by
  obtain ⟨η⟩ := secEmulC_iff_coPara2ε.1 h
  obtain ⟨es⟩ := (HoCat.homMk_eq_iff (B := CoParaObj C) s s').1 hs
  obtain ⟨erf⟩ := (HoCat.homMk_eq_iff (B := CoParaObj C) (r.hcomp f) (r'.hcomp f')).1 hrf
  exact secEmulC_iff_coPara2ε.2 ⟨(CoPara2ε.cellComp es.inv η).compCell erf.hom⟩

/-- Secure emulation is preserved by conjugation with morphisms of `C`: the two resources
precomposed with `a`, the real resource and the protocol related by the isomorphism `e`, and
the protocol and the ideal resource postcomposed with `b`, with the same grade. -/
theorem SecEmulC.conj {ε : ℝ≥0∞} {A X Y A' X' Y' : C}
    {r : CoPara1 (CoParaObj.mk A) (CoParaObj.mk X)} {f : CoPara1 (CoParaObj.mk X) (CoParaObj.mk Y)}
    {s : CoPara1 (CoParaObj.mk A) (CoParaObj.mk Y)}
    {r' : CoPara1 (CoParaObj.mk A') (CoParaObj.mk X')}
    {f' : CoPara1 (CoParaObj.mk X') (CoParaObj.mk Y')}
    {s' : CoPara1 (CoParaObj.mk A') (CoParaObj.mk Y')} (h : SecEmulC d ε r f s) (a : A' ⟶ A)
    (e : X ≅ X') (b : Y ⟶ Y')
    (hr : HoCat.homMk (B := CoParaObj C) r' =
      coParaHoEmbed.map a ≫ HoCat.homMk r ≫ coParaHoEmbed.map e.hom)
    (hf : HoCat.homMk (B := CoParaObj C) f' =
      coParaHoEmbed.map e.inv ≫ HoCat.homMk f ≫ coParaHoEmbed.map b)
    (hs : HoCat.homMk (B := CoParaObj C) s' =
      coParaHoEmbed.map a ≫ HoCat.homMk s ≫ coParaHoEmbed.map b) :
    SecEmulC d ε r' f' s' := by
  have h1 := (h.precomp (A' := CoParaObj.mk A') a).comp
    ((SecEmulC.id d (s.precomp (A' := CoParaObj.mk A') a)).whisker (CoPara1.ofHom b))
  rw [add_zero] at h1
  refine h1.of_homMk_eq ?_ ?_
  · change HoCat.homMk (B := CoParaObj C) (s.precomp (A' := CoParaObj.mk A') a) ≫
      coParaHoEmbed.map b = _
    rw [homMk_precomp, hs]
    exact Category.assoc _ _ _
  · change HoCat.homMk (B := CoParaObj C) (r.precomp (A' := CoParaObj.mk A') a) ≫
      (HoCat.homMk (B := CoParaObj C) f ≫ coParaHoEmbed.map b) = _
    rw [homMk_precomp, hr, hf]
    have key : ∀ {W₀ W₁ W₂ W₃ W₄ W₅ : BdC C} (p : W₀ ⟶ W₁) (q : W₁ ⟶ W₂) (x : W₂ ⟶ W₃)
        (y : W₃ ⟶ W₂) (u : W₂ ⟶ W₄) (w : W₄ ⟶ W₅), x ≫ y = 𝟙 _ →
          (p ≫ q) ≫ (u ≫ w) = (p ≫ q ≫ x) ≫ (y ≫ u ≫ w) := by
      intro _ _ _ _ _ _ p q x y u w hxy
      simp only [Category.assoc, reassoc_of% hxy]
    exact key _ _ _ _ _ _ (coParaHoEmbed.mapIso e).hom_inv_id

/-- Restriction of resources along a morphism of bases, the identity on classes. -/
noncomputable def resCRestrict {A A' : CoParaObj C} (g : A'.out ⟶ A.out) :
    ResourceC d A ⥤ ResourceC d A' where
  obj := ResourceC.restrict g
  map f := ⟨f.hom, f.secure.precomp g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A resource is isomorphic, by the identity class, to its restriction along `g` and then along a
left inverse `g'` of `g`. -/
noncomputable def ResourceC.restrictRestrictIso {A A' : CoParaObj C} {g : A'.out ⟶ A.out}
    {g' : A.out ⟶ A'.out} (h : g' ≫ g = 𝟙 _) (R : ResourceC d A) :
    R ≅ (R.restrict g).restrict g' where
  hom := ⟨𝟙 _, by
    change SecEmulHomC d 0 R.res (𝟙 _) ((R.res.precomp g).precomp g')
    rw [CoPara1.precomp_precomp h]
    exact SecEmulHomC.id R.res⟩
  inv := ⟨𝟙 _, by
    change SecEmulHomC d 0 ((R.res.precomp g).precomp g') (𝟙 _) R.res
    rw [CoPara1.precomp_precomp h]
    exact SecEmulHomC.id R.res⟩
  hom_inv_id := SecEmHomC.ext (Category.id_comp _)
  inv_hom_id := SecEmHomC.ext (Category.id_comp _)

/-- Resources over isomorphic bases form equivalent categories: restriction along the
isomorphism, the identity on classes. -/
noncomputable def resCBaseEquiv {A A' : CoParaObj C} (e : A'.out ≅ A.out) :
    ResourceC d A ≌ ResourceC d A' :=
  CategoryTheory.Equivalence.mk (resCRestrict e.hom) (resCRestrict e.inv)
    (NatIso.ofComponents (fun R => ResourceC.restrictRestrictIso e.inv_hom_id R)
      (fun _ => SecEmHomC.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun R => (ResourceC.restrictRestrictIso e.hom_inv_id R).symm)
      (fun _ => SecEmHomC.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))

section Tensor

variable [SymmetricCategory C]

/-- The tensor of two resources. -/
def ResourceC.tensor (R S : ResourceC d) : ResourceC d where
  carrier := R.carrier ⊗ S.carrier
  res := R.res.tensorRes S.res

/-- The unit resource: the identity of the tensor unit. -/
def ResourceC.unit (d : HomDist C) : ResourceC d where
  carrier := 𝟙_ C
  res := CoPara1.id _

/-- Secure emulations by classes at grade `0` are closed under the tensor. -/
theorem secEmulHomC_tensor_zero [d.ResTensorClosed] {R₁ S₁ R₂ S₂ : ResourceC d}
    {φ₁ : HoCat.of (CoParaObj.mk R₁.carrier) ⟶ HoCat.of (CoParaObj.mk S₁.carrier)}
    {φ₂ : HoCat.of (CoParaObj.mk R₂.carrier) ⟶ HoCat.of (CoParaObj.mk S₂.carrier)}
    (h₁ : SecEmulHomC d 0 R₁.res φ₁ S₁.res) (h₂ : SecEmulHomC d 0 R₂.res φ₂ S₂.res) :
    SecEmulHomC d 0 (R₁.tensor R₂).res (bdCTensorHom φ₁ φ₂) (S₁.tensor S₂).res := by
  obtain ⟨f₁, rfl, hf₁⟩ := h₁
  obtain ⟨f₂, rfl, hf₂⟩ := h₂
  exact ⟨CoPara1.tensor f₁ f₂, rfl, HomDist.ResTensorClosed.secEmulC_tensorRes hf₁ hf₂⟩

/-- Secure emulations by classes are closed under the tensor, with grades adding. -/
theorem secEmulHomC_tensor [d.TensorStable] {ε₁ ε₂ : ℝ≥0∞} {R₁ S₁ R₂ S₂ : ResourceC d}
    {φ₁ : HoCat.of (CoParaObj.mk R₁.carrier) ⟶ HoCat.of (CoParaObj.mk S₁.carrier)}
    {φ₂ : HoCat.of (CoParaObj.mk R₂.carrier) ⟶ HoCat.of (CoParaObj.mk S₂.carrier)}
    (h₁ : SecEmulHomC d ε₁ R₁.res φ₁ S₁.res) (h₂ : SecEmulHomC d ε₂ R₂.res φ₂ S₂.res) :
    SecEmulHomC d (ε₁ + ε₂) (R₁.tensor R₂).res (bdCTensorHom φ₁ φ₂) (S₁.tensor S₂).res := by
  obtain ⟨f₁, rfl, hf₁⟩ := h₁
  obtain ⟨f₂, rfl, hf₂⟩ := h₂
  exact ⟨CoPara1.tensor f₁ f₂, rfl, hf₁.tensorRes hf₂⟩

/-- Theorem III.11, graded, parallel part: the hom-distance of a tensor is at most the sum. -/
theorem secEmulDistC_tensor [d.TensorStable] (R₁ S₁ R₂ S₂ : ResourceC d)
    (φ₁ : HoCat.of (CoParaObj.mk R₁.carrier) ⟶ HoCat.of (CoParaObj.mk S₁.carrier))
    (φ₂ : HoCat.of (CoParaObj.mk R₂.carrier) ⟶ HoCat.of (CoParaObj.mk S₂.carrier)) :
    secEmulDistC (R₁.tensor R₂) (S₁.tensor S₂) (bdCTensorHom φ₁ φ₂) ≤
      secEmulDistC R₁ S₁ φ₁ + secEmulDistC R₂ S₂ φ₂ := by
  simp only [secEmulDistC, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun ε₂ h₂ => le_iInf₂ fun ε₁ h₁ =>
    iInf₂_le (ε₁ + ε₂) (secEmulHomC_tensor h₁ h₂)

/-- Associativity of the tensor of two-fold tensors of states along the associators. -/
theorem tensorRes_assoc_proc {B₁ P₁ B₂ P₂ B₃ P₃ : C} (p₁ : 𝟙_ C ⟶ B₁ ⊗ P₁)
    (p₂ : 𝟙_ C ⟶ B₂ ⊗ P₂) (p₃ : 𝟙_ C ⟶ B₃ ⊗ P₃) :
    ((λ_ (𝟙_ C)).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ ((p₁ ⊗ₘ p₂) ≫ tensorμ B₁ P₁ B₂ P₂)) ⊗ₘ p₃) ≫
        tensorμ (B₁ ⊗ B₂) (P₁ ⊗ P₂) B₃ P₃)) ≫
        ((α_ B₁ B₂ B₃).hom ⊗ₘ (α_ P₁ P₂ P₃).hom) =
      (λ_ (𝟙_ C)).inv ≫ ((p₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ ((p₂ ⊗ₘ p₃) ≫ tensorμ B₂ P₂ B₃ P₃))) ≫
        tensorμ B₁ P₁ (B₂ ⊗ B₃) (P₂ ⊗ P₃)) := by
  have hs : (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by monoidal
  have h := tensor_assoc_proc p₁ p₂ p₃
  simp only [Category.assoc] at h
  rw [← whiskerRight_comp_tensorHom, ← whiskerLeft_comp_tensorHom]
  simp only [Category.assoc]
  rw [h, reassoc_of% hs]

/-- The left unit law of the tensor of states. -/
theorem tensorRes_leftUnit_proc {B P : C} (p : 𝟙_ C ⟶ B ⊗ P) :
    ((λ_ (𝟙_ C)).inv ≫ (((ρ_ (𝟙_ C)).inv ⊗ₘ p) ≫ tensorμ (𝟙_ C) (𝟙_ C) B P)) ≫
      ((λ_ B).hom ⊗ₘ (λ_ P).hom) = p := by
  rw [Category.assoc, tensor_leftUnit_proc, Iso.inv_hom_id_assoc]

/-- The right unit law of the tensor of states. -/
theorem tensorRes_rightUnit_proc {B P : C} (p : 𝟙_ C ⟶ B ⊗ P) :
    ((λ_ (𝟙_ C)).inv ≫ ((p ⊗ₘ (ρ_ (𝟙_ C)).inv) ≫ tensorμ B P (𝟙_ C) (𝟙_ C))) ≫
      ((ρ_ B).hom ⊗ₘ (ρ_ P).hom) = p := by
  have hu : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by monoidal
  rw [Category.assoc, tensor_rightUnit_proc, hu, Iso.inv_hom_id_assoc]

/-- Associativity of the tensor of resources, up to an invertible 2-cell. -/
theorem tensorRes_assoc_iso (R₁ R₂ R₃ : ResourceC d) :
    Nonempty (((R₁.tensor R₂).tensor R₃).res.hcomp
      (CoPara1.ofHom (α_ R₁.carrier R₂.carrier R₃.carrier).hom) ≅
        (R₁.tensor (R₂.tensor R₃)).res) :=
  ⟨hcompOfHomIso _ (α_ R₁.res.param R₂.res.param R₃.res.param)
    (tensorRes_assoc_proc R₁.res.proc R₂.res.proc R₃.res.proc)⟩

/-- The unit resource is a left unit of the tensor of resources, up to an invertible 2-cell. -/
theorem tensorRes_leftUnit_iso (R : ResourceC d) :
    Nonempty (((ResourceC.unit d).tensor R).res.hcomp (CoPara1.ofHom (λ_ R.carrier).hom) ≅
      R.res) :=
  ⟨hcompOfHomIso _ (λ_ R.res.param) (tensorRes_leftUnit_proc R.res.proc)⟩

/-- The unit resource is a right unit of the tensor of resources, up to an invertible 2-cell. -/
theorem tensorRes_rightUnit_iso (R : ResourceC d) :
    Nonempty ((R.tensor (ResourceC.unit d)).res.hcomp (CoPara1.ofHom (ρ_ R.carrier).hom) ≅
      R.res) :=
  ⟨hcompOfHomIso _ (ρ_ R.res.param) (tensorRes_rightUnit_proc R.res.proc)⟩

/-- The symmetry law of the tensor of states. -/
theorem tensorRes_braid_proc {B₁ P₁ B₂ P₂ : C} (p₁ : 𝟙_ C ⟶ B₁ ⊗ P₁) (p₂ : 𝟙_ C ⟶ B₂ ⊗ P₂) :
    ((λ_ (𝟙_ C)).inv ≫ ((p₁ ⊗ₘ p₂) ≫ tensorμ B₁ P₁ B₂ P₂)) ≫
        ((β_ B₁ B₂).hom ⊗ₘ (β_ P₁ P₂).hom) =
      (λ_ (𝟙_ C)).inv ≫ ((p₂ ⊗ₘ p₁) ≫ tensorμ B₂ P₂ B₁ P₁) := by
  rw [Category.assoc, tensor_braid_proc, braiding_tensorUnit_left]
  monoidal

/-- The tensor of resources is symmetric, up to an invertible 2-cell. -/
theorem tensorRes_braid_iso (R₁ R₂ : ResourceC d) :
    Nonempty ((R₁.tensor R₂).res.hcomp (CoPara1.ofHom (β_ R₁.carrier R₂.carrier).hom) ≅
      (R₂.tensor R₁).res) :=
  ⟨hcompOfHomIso _ (β_ R₁.res.param R₂.res.param) (tensorRes_braid_proc R₁.res.proc R₂.res.proc)⟩

/-- The tensor data of resources: the tensor of resources and of classes, and the images of the
associator and the unitors of `C`. -/
@[instance_reducible]
noncomputable def resCMonoidalStruct (d : HomDist C) [d.ResTensorClosed] :
    MonoidalCategoryStruct (ResourceC d) where
  tensorObj := ResourceC.tensor
  whiskerLeft R _ _ f := ⟨bdCTensorHom (𝟙 (HoCat.of (CoParaObj.mk R.carrier))) f.hom,
    secEmulHomC_tensor_zero (SecEmulHomC.id R.res) f.secure⟩
  whiskerRight f S := ⟨bdCTensorHom f.hom (𝟙 (HoCat.of (CoParaObj.mk S.carrier))),
    secEmulHomC_tensor_zero f.secure (SecEmulHomC.id S.res)⟩
  tensorHom f g := ⟨bdCTensorHom f.hom g.hom, secEmulHomC_tensor_zero f.secure g.secure⟩
  tensorUnit := ResourceC.unit d
  associator R₁ R₂ R₃ := resIsoOfEmbed (α_ R₁.carrier R₂.carrier R₃.carrier)
    (tensorRes_assoc_iso R₁ R₂ R₃)
  leftUnitor R := resIsoOfEmbed (λ_ R.carrier) (tensorRes_leftUnit_iso R)
  rightUnitor R := resIsoOfEmbed (ρ_ R.carrier) (tensorRes_rightUnit_iso R)

/-- Theorem III.11 at grade `0`: resources and secure emulations form a monoidal category. -/
@[instance_reducible]
noncomputable def resCMonoidal (d : HomDist C) [d.ResTensorClosed] :
    MonoidalCategory (ResourceC d) :=
  letI := resCMonoidalStruct d
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun R S => SecEmHomC.ext (bdCTensorHom_id
      (HoCat.of (CoParaObj.mk R.carrier)) (HoCat.of (CoParaObj.mk S.carrier))))
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      SecEmHomC.ext (bdCTensorHom_comp f₁.hom f₂.hom g₁.hom g₂.hom))
    (associator_naturality := fun f₁ f₂ f₃ =>
      SecEmHomC.ext (bdC_associator_natural f₁.hom f₂.hom f₃.hom))
    (leftUnitor_naturality := fun f => SecEmHomC.ext (bdC_leftUnitor_natural f.hom))
    (rightUnitor_naturality := fun f => SecEmHomC.ext (bdC_rightUnitor_natural f.hom))
    (pentagon := fun R₁ R₂ R₃ R₄ => SecEmHomC.ext (MonoidalCategory.pentagon (C := BdC C)
      (HoCat.of (CoParaObj.mk R₁.carrier)) (HoCat.of (CoParaObj.mk R₂.carrier))
      (HoCat.of (CoParaObj.mk R₃.carrier)) (HoCat.of (CoParaObj.mk R₄.carrier))))
    (triangle := fun R₁ R₂ => SecEmHomC.ext (MonoidalCategory.triangle (C := BdC C)
      (HoCat.of (CoParaObj.mk R₁.carrier)) (HoCat.of (CoParaObj.mk R₂.carrier))))

/-- Theorem III.11 at grade `0`: resources and secure emulations form a symmetric monoidal
category. -/
@[instance_reducible]
noncomputable def resCSymmetric (d : HomDist C) [d.ResTensorClosed] :
    @SymmetricCategory (ResourceC d) _ (resCMonoidal d) :=
  letI := resCMonoidal d
  { braiding := fun R S => resIsoOfEmbed (β_ R.carrier S.carrier) (tensorRes_braid_iso R S)
    braiding_naturality_right := fun R _ _ f =>
      SecEmHomC.ext (bdC_braiding_natural (𝟙 (HoCat.of (CoParaObj.mk R.carrier))) f.hom)
    braiding_naturality_left := fun f R =>
      SecEmHomC.ext (bdC_braiding_natural f.hom (𝟙 (HoCat.of (CoParaObj.mk R.carrier))))
    hexagon_forward := fun R₁ R₂ R₃ => SecEmHomC.ext (BraidedCategory.hexagon_forward (C := BdC C)
      (HoCat.of (CoParaObj.mk R₁.carrier)) (HoCat.of (CoParaObj.mk R₂.carrier))
      (HoCat.of (CoParaObj.mk R₃.carrier)))
    hexagon_reverse := fun R₁ R₂ R₃ => SecEmHomC.ext (BraidedCategory.hexagon_reverse (C := BdC C)
      (HoCat.of (CoParaObj.mk R₁.carrier)) (HoCat.of (CoParaObj.mk R₂.carrier))
      (HoCat.of (CoParaObj.mk R₃.carrier)))
    symmetry := fun R₁ R₂ => SecEmHomC.ext (SymmetricCategory.symmetry (C := BdC C)
      (HoCat.of (CoParaObj.mk R₁.carrier)) (HoCat.of (CoParaObj.mk R₂.carrier))) }

end Tensor

end CatCrypt.Crypto
