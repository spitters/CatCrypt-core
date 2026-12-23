/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCCostSys
public import CatCryptCore.Crypto.ProtBicatTimed
public import CatCryptCore.Crypto.MonadCostModel
public import Mathlib.CategoryTheory.Category.KleisliCat
public import CatCryptCore.ForMathlib.CategoryTheory.WideSubcategoryEquiv
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Cost gradings of categories

A cost grading of a category `C` by a preordered additive monoid `G` is a predicate
`Costed f g` on the morphisms of `C` and the grades, monotone in the grade, holding at the
identities at a unit grade and closed under composition at the sum of the grades plus an
overhead constant. The morphisms with some grade form a multiplicative `MorphismProperty` and
hence a wide subcategory. Three cost theories of the workspace are instances.

## Main definitions

* `CatCrypt.Crypto.CostGrading`: a cost grading; `CostGrading.wide` the morphisms with some
  grade, `CostGrading.Cat` the wide subcategory on them.
* `CatCrypt.Crypto.MonoidalCostGrading`: a cost grading of a monoidal category closed under the
  tensor product at the join of the grades plus an overhead constant.
* `CatCrypt.Crypto.costModelGrading`: the grading of `KleisliCat T` by the cost bounds of a
  `MonadCostModel`.
* `CatCrypt.Crypto.effGrading`: the grading of each hom-category of `ProtBicat T` by the cost
  bound of the simulator.
* `CatCrypt.Crypto.UCCostSys.sysCostGrading`: the monoidal grading of `SysCat` by the cost
  certificates at grades `(a, b)`.

## Main results

* `CostGrading.wide_isMultiplicative`, `MonoidalCostGrading.wide_isMonoidal`: the costed
  morphisms form a (monoidal) wide subcategory.
* `costModelGrading_costed_iff_spComp`: at `SPComp` the costed arrows of the grading by the
  query-cost model are those with a time certificate `SPKleisliTime`
  (`spKleisliTime_iff_costBounded`).
* `effProp_eq_wide`: the efficient 2-cells of a hom-category of `ProtBicat T` are the costed
  morphisms of `effGrading`.
* `UCCostSys.costed_eq_wide`, `UCCostSys.costSysCatEquiv`: the cost-bounded morphisms of
  `SysCat` are the costed morphisms of `sysCostGrading`, and `CostSysCat` is equivalent to
  its wide subcategory.

## References

* S. Katsumata, *Parametric effect monads and semantics of effect systems*, POPL 2014.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace CatCrypt.Crypto

open CategoryTheory MonoidalCategory

/-- A cost grading of the category `C` by the preordered additive monoid `G`: a predicate
`Costed f g`, monotone in the grade `g`, holding at each identity at the grade `unit`, and
closed under composition at the sum of the grades plus the grade `overhead`. -/
structure CostGrading (C : Type u) [Category.{v} C] (G : Type w) [AddMonoid G] [Preorder G] where
  /-- The morphism `f` has cost at most the grade `g`. -/
  Costed : ∀ {X Y : C}, (X ⟶ Y) → G → Prop
  /-- The grade of the identities. -/
  unit : G
  /-- The grade added by a composite. -/
  overhead : G
  /-- A grade may be weakened. -/
  mono : ∀ {X Y : C} {f : X ⟶ Y} {g g' : G}, Costed f g → g ≤ g' → Costed f g'
  /-- The identities have the grade `unit`. -/
  id_mem : ∀ X : C, Costed (𝟙 X) unit
  /-- The grades of a composite add, plus `overhead`. -/
  comp_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {f' : Y ⟶ Z} {g g' : G}, Costed f g → Costed f' g' →
    Costed (f ≫ f') (g + g' + overhead)

namespace CostGrading

variable {C : Type u} [Category.{v} C] {G : Type w} [AddMonoid G] [Preorder G]

/-- The costed morphisms: those with some grade. -/
def wide (c : CostGrading C G) : MorphismProperty C := fun _ _ f => ∃ g, c.Costed f g

/-- The costed morphisms contain the identities and are closed under composition. -/
instance wide_isMultiplicative (c : CostGrading C G) : c.wide.IsMultiplicative where
  id_mem X := ⟨c.unit, c.id_mem X⟩
  comp_mem _ _ hf hg := by
    obtain ⟨g, hf⟩ := hf
    obtain ⟨g', hg⟩ := hg
    exact ⟨_, c.comp_mem hf hg⟩

/-- The wide subcategory of the costed morphisms. -/
abbrev Cat (c : CostGrading C G) : Type u := WideSubcategory c.wide

/-- A composite has every grade above the sum of the grades plus the overhead. -/
theorem costed_comp_of_le (c : CostGrading C G) {X Y Z : C} {f : X ⟶ Y} {f' : Y ⟶ Z}
    {g g' h : G} (hf : c.Costed f g) (hf' : c.Costed f' g') (hle : g + g' + c.overhead ≤ h) :
    c.Costed (f ≫ f') h :=
  c.mono (c.comp_mem hf hf') hle

end CostGrading

/-- A cost grading of a monoidal category closed under the tensor product at the join of the
grades plus the grade `tensorOverhead`. -/
structure MonoidalCostGrading (C : Type u) [Category.{v} C] [MonoidalCategory C] (G : Type w)
    [AddMonoid G] [SemilatticeSup G] extends CostGrading C G where
  /-- The grade added by a tensor product. -/
  tensorOverhead : G
  /-- The grade of a tensor product is the join of the grades, plus `tensorOverhead`. -/
  tensor_mem : ∀ {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {f' : X₂ ⟶ Y₂} {g g' : G}, Costed f g →
    Costed f' g' → Costed (f ⊗ₘ f') (g ⊔ g' + tensorOverhead)

/-- The costed morphisms of a monoidal cost grading are closed under whiskering. -/
instance MonoidalCostGrading.wide_isMonoidal {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {G : Type w} [AddMonoid G] [SemilatticeSup G] (c : MonoidalCostGrading C G) :
    c.wide.IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' _ fun _ _ hf hg => by
    obtain ⟨g, hf⟩ := hf
    obtain ⟨g', hg⟩ := hg
    exact ⟨_, c.tensor_mem hf hg⟩

/-! ## Kleisli categories: cost models -/

section Kleisli

open UCMonad CatCrypt.Core

variable (T : Type → Type) [UCMonadBase T]

/-- The grading of `KleisliCat T` by the cost bounds of a cost model: identities at `0`, the
bounds add with no overhead. -/
noncomputable def costModelGrading [MonadCostModel T] : CostGrading (KleisliCat T) ℕ where
  Costed f n := costBounded n f
  unit := 0
  overhead := 0
  mono h hle := costBounded_mono hle h
  id_mem _ := costBounded_pure
  comp_mem hf hg := by
    have h := costBounded_bind hf hg
    exact h

/-- At `SPComp` an arrow is costed at `t` by the grading of the query-cost model iff it has a
time certificate within `t`. -/
theorem costModelGrading_costed_iff_spComp {α β : Type} (f : α → SPComp β) (t : ℕ) :
    SPKleisliTime f t ↔ (costModelGrading SPComp).Costed (X := α) (Y := β) f t :=
  CatCrypt.Core.spKleisliTime_iff_costBounded f t

end Kleisli

/-! ## The hom-categories of the protocol bicategory -/

section Prot

open UCMonad

variable {T : Type → Type} [UCMonadBase T] [MonadCostModel T]

/-- The grading of a hom-category of `ProtBicat T` by the cost bound of the simulator of a
2-cell: identities at `0`, the bounds add under vertical composition with no overhead. -/
noncomputable def effGrading (a b : ProtBicat T) : CostGrading (a ⟶ b) ℕ where
  Costed f t := costBounded t (ProtMor.sim f)
  unit := 0
  overhead := 0
  mono h hle := costBounded_mono hle h
  id_mem _ := costBounded_pureMap id
  comp_mem hf hg := by
    have h := costBounded_bind hf hg
    exact h

/-- The efficient 2-cells of a hom-category of `ProtBicat T` are the costed morphisms of
`effGrading`. -/
theorem effProp_eq_wide (a b : ProtBicat T) : effProp a b = (effGrading a b).wide :=
  MorphismProperty.ext _ _ fun _ _ _ => Iff.rfl

/-- The costed 2-cells of the gradings `effGrading` contain the identities, the unitors and the
associators and are closed under vertical composition and whiskering. -/
instance effGrading_isWideOn2Cells :
    Bicategory.IsWideOn2Cells (B := ProtBicat T) fun a b => (effGrading a b).wide := by
  have h : (fun a b : ProtBicat T => (effGrading a b).wide) = effProp :=
    funext₂ fun a b => (effProp_eq_wide a b).symm
  rw [h]
  infer_instance

end Prot

/-! ## Systems -/

namespace UCCostSys

open UCTransparent

/-- The monoidal grading of `SysCat` by the cost certificates at the grades `(a, b)`:
identities at `(1, 0)`, the overhead `(kSeq, 0)` of the cascade and `(kPar, 0)` of the
tensor. -/
def sysCostGrading : MonoidalCostGrading SysCat (ℕ × ℕ) where
  Costed f g := costedAt g.1 g.2 f
  unit := (1, 0)
  overhead := (CostCert.kSeq, 0)
  mono h hle := by
    obtain ⟨A, hA, ⟨c⟩⟩ := h
    exact ⟨A, hA, ⟨c.mono hle.1 hle.2⟩⟩
  id_mem X := costedAt_id X
  comp_mem hf hg := by
    have h := costedAt_comp hf hg
    exact h
  tensorOverhead := (CostCert.kPar, 0)
  tensor_mem hf hg := costedAt_tensorHom hf hg

/-- The cost-bounded morphisms of `SysCat` are the costed morphisms of `sysCostGrading`. -/
theorem costed_eq_wide : costed = sysCostGrading.wide :=
  MorphismProperty.ext _ _ fun _ _ _ => by
    simp only [costed, CostGrading.wide, sysCostGrading, Prod.exists]

/-- `CostSysCat` is equivalent to the wide subcategory of `sysCostGrading`. -/
noncomputable def costSysCatEquiv : CostSysCat ≌ sysCostGrading.Cat :=
  wideSubcategoryEquivOfEq costed_eq_wide

end UCCostSys

end CatCrypt.Crypto
