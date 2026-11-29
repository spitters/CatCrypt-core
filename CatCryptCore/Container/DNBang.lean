/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Container.DillerNahm
public import CatCryptCore.Container.ExpectedDN
public import PolyFun.PFunctor.Lens.Bang
public import PolyFun.PFunctor.Lens.BangW
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# The Diller–Nahm category as the co-Kleisli category of the multiset exponential

The multiset exponential `PFunctor.bang P` of a polynomial functor `P` and its comonad on the
category of lenses (`PFunctor.LensCat.bangComonad`) are defined in PolyFun. A lens
`bang P ⇆ Q` has the data of a Diller–Nahm morphism `P → Q`: a forward map on shapes and a
backward map from a position of `Q` to a finite multiset of positions of `P`. The Diller–Nahm
category is the co-Kleisli category of the exponential (de Paiva, *The Dialectica categories*,
Tech. Rep. UCAM-CL-TR-213, 1991; Hofstra, *The Dialectica monad and its cousins*, CRM Proc.
Lecture Notes 53, 2011; Moss and von Glehn, *Dialectica models of type theory*, LICS 2018, §8).

The exponential `PFunctor.bangW S P` with weights in a commutative semiring `S` has the
finitely supported weightings `P.B a →₀ S` as positions; at `S = ℝ≥0` the lenses out of it are
the morphisms with expected demands `EDNLens`.

## Main definitions

* `DNLens.toBangLens`, `DNLens.ofBangLens`, `DNLens.equivBangLens` — a Diller–Nahm morphism
  as a lens out of the exponential;
* `DNCat` — the Diller–Nahm category; `dnCokleisliEquiv` — its equivalence with the co-Kleisli
  category of `PFunctor.LensCat.bangComonad`, the identity on objects and
  `DNLens.equivBangLens` on hom-sets;
* `EDNLens.equivBangWLens` — the morphisms with expected demands as lenses out of the exponential
  with weights in a semiring.

## Main results

* `DNLens.toBangLens_id`, `DNLens.toBangLens_comp` — the identity of the Diller–Nahm category is
  the counit, and its composite is the co-Kleisli composite `g ∘ bang f ∘ δ`;
* `EDNLens.toBangWLens_id`, `EDNLens.toBangWLens_comp` — the same statements for expected
  demands at weights in `ℝ≥0`.

Search words: Dialectica category, Diller–Nahm, linear logic, exponential, of-course modality,
comonad, co-Kleisli category, weakening, contraction, dereliction, digging, finite multiset,
weighted exponential, expected demand, lens, polynomial functor.
-/

set_option autoImplicit false

@[expose] public section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace CatCrypt.Container

open PFunctor CategoryTheory

/-- A lens with equal forward maps is determined by its backward map. -/
theorem lens_mk_congr {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {fA : P.A → Q.A}
    {b₁ b₂ : ∀ a, Q.B (fA a) → P.B a} (h : ∀ a y, b₁ a y = b₂ a y) :
    (Lens.mk fA b₁ : Lens P Q) = Lens.mk fA b₂ := by
  congr 1
  funext a y
  exact h a y

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}

/-! ## Diller–Nahm morphisms as lenses out of the exponential -/

namespace DNLens

/-- A Diller–Nahm morphism as a lens out of the exponential. -/
def toBangLens (g : DNLens P Q) : Lens (bang P) Q where
  toFunA := g.toFunA
  toFunB := g.toFunB

/-- A lens out of the exponential as a Diller–Nahm morphism. -/
def ofBangLens (l : Lens (bang P) Q) : DNLens P Q where
  toFunA := l.toFunA
  toFunB := l.toFunB

/-- The Diller–Nahm morphisms `P → Q` are the lenses `bang P ⇆ Q`. -/
def equivBangLens : DNLens P Q ≃ Lens (bang P) Q where
  toFun := toBangLens
  invFun := ofBangLens
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity of the Diller–Nahm category is the counit of the exponential. -/
theorem toBangLens_id (P : PFunctor.{u, v}) : (DNLens.id P).toBangLens = Lens.bangCounit P :=
  lens_mk_congr fun _ _ => rfl

/-- The composite of the Diller–Nahm category is the co-Kleisli composite
`g ∘ bang f ∘ δ`. -/
theorem toBangLens_comp (g : DNLens Q R) (f : DNLens P Q) :
    (comp g f).toBangLens =
      Lens.comp g.toBangLens (Lens.comp (Lens.bangMap f.toBangLens) (Lens.bangComult P)) :=
  lens_mk_congr fun _ _ => rfl

end DNLens

/-! ## The Diller–Nahm category -/

set_option linter.checkUnivs false in
/-- The Diller–Nahm category: polynomial functors with Diller–Nahm morphisms. -/
structure DNCat : Type max (u + 1) (v + 1) where
  /-- Regard a polynomial functor as an object of the Diller–Nahm category. -/
  of ::
  /-- The polynomial functor underlying an object. -/
  toPFunctor : PFunctor.{u, v}

namespace DNCat

instance instCategory : Category DNCat.{u, v} where
  Hom P Q := DNLens P.toPFunctor Q.toPFunctor
  id P := DNLens.id P.toPFunctor
  comp f g := DNLens.comp g f
  id_comp f := DNLens.comp_id f
  comp_id f := DNLens.id_comp f
  assoc f g h := (DNLens.comp_assoc h g f).symm

end DNCat

/-! ## Expected demands as lenses out of the weighted exponential -/

namespace EDNLens

/-- A morphism with expected demands as a lens out of the exponential with weights in `ℝ≥0`. -/
def toBangWLens (g : EDNLens P Q) : Lens (bangW NNReal P) Q where
  toFunA := g.toFunA
  toFunB := g.toFunB

/-- A lens out of the exponential with weights in `ℝ≥0` as a morphism with expected demands. -/
def ofBangWLens (l : Lens (bangW NNReal P) Q) : EDNLens P Q where
  toFunA := l.toFunA
  toFunB := l.toFunB

/-- The morphisms with expected demands `P → Q` are the lenses `bangW ℝ≥0 P ⇆ Q`. -/
def equivBangWLens : EDNLens P Q ≃ Lens (bangW NNReal P) Q where
  toFun := toBangWLens
  invFun := ofBangWLens
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity with expected demands is the counit of the weighted exponential. -/
theorem toBangWLens_id (P : PFunctor.{u, v}) :
    (EDNLens.id P).toBangWLens = Lens.bangWCounit NNReal P :=
  lens_mk_congr fun _ _ => rfl

/-- The composite with expected demands is the co-Kleisli composite of the weighted
exponential. -/
theorem toBangWLens_comp (g : EDNLens Q R) (f : EDNLens P Q) :
    (comp g f).toBangWLens =
      Lens.comp g.toBangWLens
        (Lens.comp (Lens.bangWMap f.toBangWLens) (Lens.bangWComult NNReal P)) :=
  lens_mk_congr fun a z =>
    (Finsupp.linearCombination_mapDomain (R := NNReal) (v' := id) (f := f.toFunB a)
      (l := g.toFunB (f.toFunA a) z)).symm

end EDNLens

/-! ## The co-Kleisli category -/

namespace DNCat

/-- The functor from the Diller–Nahm category to the co-Kleisli category of the exponential:
the identity on objects and `DNLens.toBangLens` on morphisms. -/
def toCokleisli : DNCat.{u, v} ⥤ Cokleisli LensCat.bangComonad.{u, v} where
  obj P := .mk _ (LensCat.of P.toPFunctor)
  map f := .mk (DNLens.toBangLens f)
  map_id P := Cokleisli.hom_ext (DNLens.toBangLens_id P.toPFunctor)
  map_comp f g := Cokleisli.hom_ext (DNLens.toBangLens_comp g f)

/-- The functor from the co-Kleisli category of the exponential to the Diller–Nahm category:
the identity on objects and `DNLens.ofBangLens` on morphisms. -/
def ofCokleisli : Cokleisli LensCat.bangComonad.{u, v} ⥤ DNCat.{u, v} where
  obj X := of X.of.toPFunctor
  map f := DNLens.ofBangLens f.of
  map_id X := DNLens.equivBangLens.symm_apply_eq.2 (DNLens.toBangLens_id X.of.toPFunctor).symm
  map_comp f g := DNLens.equivBangLens.symm_apply_eq.2
    (DNLens.toBangLens_comp (DNLens.ofBangLens g.of) (DNLens.ofBangLens f.of)).symm

end DNCat

/-- **The Diller–Nahm category is the co-Kleisli category of the exponential.** The equivalence
is the identity on objects and `DNLens.equivBangLens` on hom-sets; its unit and counit are
identities. -/
def dnCokleisliEquiv : DNCat.{u, v} ≌ Cokleisli LensCat.bangComonad.{u, v} :=
  CategoryTheory.Equivalence.mk DNCat.toCokleisli DNCat.ofCokleisli
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun f => (Category.comp_id f).trans (Category.id_comp f).symm)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

end CatCrypt.Container
