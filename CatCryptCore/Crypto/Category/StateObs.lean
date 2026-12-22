/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Topology.EMetricSpace.Defs

/-!
# Distances on the hom-sets of a monoidal category

A distance on the hom-sets of a category that composition does not increase is the graded form
of the indistinguishability relation of Farshim, Karvonen, Knispel, Kohlweiss and Wadler
(Definition III.3); the relation of the paper is distance at most `0`. An observation of states
(an object `Ω` and a reading of its states in a pseudometric space) induces such a distance: the
supremum, over ancillas, entangled input states and tests into `Ω`, of the distance of the two
readings.

## Main definitions

* `HomDist C`: an extended pseudometric on every hom-set of `C` that composition on either side
  does not increase.
* `HomDist.TensorStable`: the tensor of morphisms does not increase the distance beyond the sum
  (Definition III.3, second clause).
* `StateObs C`: an observation of the states of a monoidal category.
* `StateObs.dist`: the test distance of two states.
* `StateObs.homDist`: the stabilised test distance on all hom-sets, as a `HomDist`.

## Main results

* `StateObs.dist_comp_le`, `StateObs.dist_tensor_le`: both clauses of Definition III.3 for the
  test distance of states.
* `StateObs.homDist_state`: on states the stabilised distance is the test distance.
* `StateObs.homDist_tensorStable`: the stabilised test distance of a braided category is
  tensor-stable.

## References

* P. Farshim, M. Karvonen, F. Knispel, M. Kohlweiss, P. Wadler, *UC, Categorically*,
  arXiv 2608.04521, Section III-A, Definition III.3.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open CategoryTheory MonoidalCategory

namespace CatCrypt.Crypto

universe w v u

/-- An extended pseudometric on every hom-set of a category that composition on either side
does not increase. -/
structure HomDist (C : Type u) [Category.{v} C] where
  /-- The distance of two parallel morphisms. -/
  dist : ∀ {A B : C}, (A ⟶ B) → (A ⟶ B) → ℝ≥0∞
  /-- A morphism is at distance `0` from itself. -/
  dist_self : ∀ {A B : C} (f : A ⟶ B), dist f f = 0
  /-- The distance is symmetric. -/
  dist_comm : ∀ {A B : C} (f g : A ⟶ B), dist f g = dist g f
  /-- The triangle inequality. -/
  dist_triangle : ∀ {A B : C} (f g h : A ⟶ B), dist f h ≤ dist f g + dist g h
  /-- Composition with a morphism after does not increase the distance. -/
  dist_comp_right_le : ∀ {A B D : C} (f g : A ⟶ B) (h : B ⟶ D),
    dist (f ≫ h) (g ≫ h) ≤ dist f g
  /-- Composition with a morphism before does not increase the distance. -/
  dist_comp_left_le : ∀ {A B D : C} (h : A ⟶ B) (f g : B ⟶ D),
    dist (h ≫ f) (h ≫ g) ≤ dist f g

variable {C : Type u} [Category.{v} C]

/-- Composition with an isomorphism after preserves the distance. -/
theorem HomDist.dist_comp_iso_right (d : HomDist C) {A B D : C} (f g : A ⟶ B) (e : B ≅ D) :
    d.dist (f ≫ e.hom) (g ≫ e.hom) = d.dist f g := by
  refine le_antisymm (d.dist_comp_right_le f g e.hom) ?_
  simpa using d.dist_comp_right_le (f ≫ e.hom) (g ≫ e.hom) e.inv

/-- Composition with an isomorphism before preserves the distance. -/
theorem HomDist.dist_comp_iso_left (d : HomDist C) {A B D : C} (e : A ≅ B) (f g : B ⟶ D) :
    d.dist (e.hom ≫ f) (e.hom ≫ g) = d.dist f g := by
  refine le_antisymm (d.dist_comp_left_le e.hom f g) ?_
  simpa using d.dist_comp_left_le e.inv (e.hom ≫ f) (e.hom ≫ g)

variable [MonoidalCategory C]

/-- The tensor of morphisms increases the distance at most to the sum of the distances
(Definition III.3, second clause, on all hom-sets). -/
class HomDist.TensorStable (d : HomDist C) : Prop where
  /-- The distance of two tensors is at most the sum of the distances of the factors. -/
  dist_tensor_le : ∀ {A₁ B₁ A₂ B₂ : C} (f₁ g₁ : A₁ ⟶ B₁) (f₂ g₂ : A₂ ⟶ B₂),
    d.dist (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) ≤ d.dist f₁ g₁ + d.dist f₂ g₂

/-- Whiskering on the right does not increase a tensor-stable distance. -/
theorem HomDist.dist_whiskerRight_le (d : HomDist C) [d.TensorStable] {A B : C} (f g : A ⟶ B)
    (Z : C) : d.dist (f ▷ Z) (g ▷ Z) ≤ d.dist f g := by
  simpa [d.dist_self] using HomDist.TensorStable.dist_tensor_le (d := d) f g (𝟙 Z) (𝟙 Z)

/-- Whiskering on the left does not increase a tensor-stable distance. -/
theorem HomDist.dist_whiskerLeft_le (d : HomDist C) [d.TensorStable] (Z : C) {A B : C}
    (f g : A ⟶ B) : d.dist (Z ◁ f) (Z ◁ g) ≤ d.dist f g := by
  simpa [d.dist_self] using HomDist.TensorStable.dist_tensor_le (d := d) (𝟙 Z) (𝟙 Z) f g

/-- An observation of states: an object, and a reading of its states in a pseudometric space. -/
structure StateObs (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object whose states are read. -/
  Ω : C
  /-- The space of readings. -/
  X : Type w
  /-- The distance of readings. -/
  [pseudo : PseudoEMetricSpace X]
  /-- The reading of a state. -/
  obs : (𝟙_ C ⟶ Ω) → X

attribute [instance] StateObs.pseudo

namespace StateObs

variable (O : StateObs.{w} C)

/-- The test distance of two states: the supremum over tests into the observed object
(Definition III.3, graded). -/
noncomputable def dist {A : C} (r s : 𝟙_ C ⟶ A) : ℝ≥0∞ :=
  ⨆ K : A ⟶ O.Ω, edist (O.obs (r ≫ K)) (O.obs (s ≫ K))

/-- A state is at test distance `0` from itself. -/
theorem dist_self {A : C} (r : 𝟙_ C ⟶ A) : O.dist r r = 0 := by
  simp [dist]

/-- The distance of the readings under one test is at most the test distance. -/
theorem le_dist {A : C} (r s : 𝟙_ C ⟶ A) (K : A ⟶ O.Ω) :
    edist (O.obs (r ≫ K)) (O.obs (s ≫ K)) ≤ O.dist r s :=
  le_iSup (fun K : A ⟶ O.Ω => edist (O.obs (r ≫ K)) (O.obs (s ≫ K))) K

/-- The test distance is symmetric. -/
theorem dist_comm {A : C} (r s : 𝟙_ C ⟶ A) : O.dist r s = O.dist s r := by
  simp [dist, edist_comm]

/-- The triangle inequality of the test distance. -/
theorem dist_triangle {A : C} (r s t : 𝟙_ C ⟶ A) : O.dist r t ≤ O.dist r s + O.dist s t :=
  iSup_le fun K => (edist_triangle _ (O.obs (s ≫ K)) _).trans
    (add_le_add (O.le_dist r s K) (O.le_dist s t K))

/-- Definition III.3, first clause: a morphism after two states does not increase their test
distance. -/
theorem dist_comp_le {A B : C} (r s : 𝟙_ C ⟶ A) (f : A ⟶ B) :
    O.dist (r ≫ f) (s ≫ f) ≤ O.dist r s :=
  iSup_le fun K => by simpa only [Category.assoc] using O.le_dist r s (f ≫ K)

/-- Definition III.3, second clause: the test distance of two tensors of states is at most the
sum of the test distances. -/
theorem dist_tensor_le {A₁ A₂ : C} (r₁ s₁ : 𝟙_ C ⟶ A₁) (r₂ s₂ : 𝟙_ C ⟶ A₂) :
    O.dist ((λ_ (𝟙_ C)).inv ≫ (r₁ ⊗ₘ r₂)) ((λ_ (𝟙_ C)).inv ≫ (s₁ ⊗ₘ s₂)) ≤
      O.dist r₁ s₁ + O.dist r₂ s₂ := by
  refine iSup_le fun K => (edist_triangle _
    (O.obs (((λ_ (𝟙_ C)).inv ≫ (s₁ ⊗ₘ r₂)) ≫ K)) _).trans (add_le_add ?_ ?_)
  · have h : ∀ t : 𝟙_ C ⟶ A₁, ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ r₂)) ≫ K =
        t ≫ ((ρ_ A₁).inv ≫ A₁ ◁ r₂ ≫ K) := by
      intro t
      simp only [tensorHom_def]
      monoidal
    rw [h, h]
    exact O.le_dist _ _ _
  · have h : ∀ t : 𝟙_ C ⟶ A₂, ((λ_ (𝟙_ C)).inv ≫ (s₁ ⊗ₘ t)) ≫ K =
        t ≫ ((λ_ A₂).inv ≫ s₁ ▷ A₂ ≫ K) := by
      intro t
      simp only [tensorHom_def']
      monoidal
    rw [h, h]
    exact O.le_dist _ _ _

/-- The stabilised test distance of two parallel morphisms: the supremum, over ancillas `E`,
states of `A ⊗ E` and tests on `B ⊗ E`, of the distance of the two readings. -/
noncomputable def homDistFun {A B : C} (f g : A ⟶ B) : ℝ≥0∞ :=
  ⨆ (E : C) (r : 𝟙_ C ⟶ A ⊗ E) (K : B ⊗ E ⟶ O.Ω),
    edist (O.obs (r ≫ f ▷ E ≫ K)) (O.obs (r ≫ g ▷ E ≫ K))

/-- The distance of the readings under one ancilla, state and test is at most the stabilised
test distance. -/
theorem le_homDistFun {A B : C} (f g : A ⟶ B) (E : C) (r : 𝟙_ C ⟶ A ⊗ E)
    (K : B ⊗ E ⟶ O.Ω) :
    edist (O.obs (r ≫ f ▷ E ≫ K)) (O.obs (r ≫ g ▷ E ≫ K)) ≤ O.homDistFun f g :=
  le_iSup_of_le E (le_iSup_of_le r (le_iSup_of_le K le_rfl))

/-- A bound on the readings under every ancilla, state and test bounds the stabilised test
distance. -/
theorem homDistFun_le {A B : C} (f g : A ⟶ B) (a : ℝ≥0∞)
    (h : ∀ (E : C) (r : 𝟙_ C ⟶ A ⊗ E) (K : B ⊗ E ⟶ O.Ω),
      edist (O.obs (r ≫ f ▷ E ≫ K)) (O.obs (r ≫ g ▷ E ≫ K)) ≤ a) :
    O.homDistFun f g ≤ a :=
  iSup_le fun E => iSup_le fun r => iSup_le fun K => h E r K

/-- The stabilised test distance is a distance on the hom-sets that composition does not
increase. -/
noncomputable def homDist : HomDist C where
  dist := O.homDistFun
  dist_self f := by
    simp [homDistFun]
  dist_comm f g := by
    simp [homDistFun, edist_comm]
  dist_triangle f g h :=
    O.homDistFun_le _ _ _ fun E r K => (edist_triangle _ (O.obs (r ≫ g ▷ E ≫ K)) _).trans
      (add_le_add (O.le_homDistFun f g E r K) (O.le_homDistFun g h E r K))
  dist_comp_right_le f g h :=
    O.homDistFun_le _ _ _ fun E r K => by
      simpa only [comp_whiskerRight, Category.assoc] using O.le_homDistFun f g E r (h ▷ E ≫ K)
  dist_comp_left_le h f g :=
    O.homDistFun_le _ _ _ fun E r K => by
      simpa only [comp_whiskerRight, Category.assoc] using O.le_homDistFun f g E (r ≫ h ▷ E) K

/-- On states the stabilised test distance is the test distance. -/
theorem homDist_state {A : C} (r s : 𝟙_ C ⟶ A) : O.homDist.dist r s = O.dist r s := by
  change O.homDistFun r s = O.dist r s
  refine le_antisymm (O.homDistFun_le _ _ _ fun E ρ K => ?_) (iSup_le fun K => ?_)
  · have h : ∀ t : 𝟙_ C ⟶ A, ρ ≫ t ▷ E ≫ K =
        t ≫ ((ρ_ A).inv ≫ A ◁ (ρ ≫ (λ_ E).hom) ≫ K) := by
      intro t
      obtain ⟨ρ', rfl⟩ : ∃ ρ' : 𝟙_ C ⟶ E, ρ = ρ' ≫ (λ_ E).inv := ⟨ρ ≫ (λ_ E).hom, by simp⟩
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        rightUnitor_inv_naturality_assoc]
      monoidal
    rw [h, h]
    exact O.le_dist _ _ _
  · have h : ∀ t : 𝟙_ C ⟶ A, (ρ_ (𝟙_ C)).inv ≫ t ▷ 𝟙_ C ≫ (ρ_ A).hom ≫ K = t ≫ K := by
      intro t
      rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
    simpa only [h] using O.le_homDistFun r s (𝟙_ C) (ρ_ (𝟙_ C)).inv ((ρ_ A).hom ≫ K)

/-- The stabilised test distance of a braided category is tensor-stable: whiskering on the right
is absorbed by the ancilla, and whiskering on the left is conjugate to it by the braiding. -/
instance homDist_tensorStable [BraidedCategory C] : O.homDist.TensorStable where
  dist_tensor_le := by
    intro A₁ B₁ A₂ B₂ f₁ g₁ f₂ g₂
    change O.homDistFun _ _ ≤ O.homDistFun _ _ + O.homDistFun _ _
    refine O.homDistFun_le _ _ _ fun E r K => (edist_triangle _
      (O.obs (r ≫ (g₁ ⊗ₘ f₂) ▷ E ≫ K)) _).trans (add_le_add ?_ ?_)
    · have h : ∀ t : A₁ ⟶ B₁, r ≫ (t ⊗ₘ f₂) ▷ E ≫ K =
          (r ≫ (α_ A₁ A₂ E).hom) ≫ t ▷ (A₂ ⊗ E) ≫ ((α_ B₁ A₂ E).inv ≫ (B₁ ◁ f₂) ▷ E ≫ K) := by
        intro t
        simp only [tensorHom_def]
        monoidal
      rw [h, h]
      exact O.le_homDistFun _ _ _ _ _
    · have h0 : ∀ t : A₂ ⟶ B₂, A₁ ◁ t = (β_ A₁ A₂).hom ≫ t ▷ A₁ ≫ (β_ A₁ B₂).inv := by
        intro t
        rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
      have h : ∀ t : A₂ ⟶ B₂, r ≫ (g₁ ⊗ₘ t) ▷ E ≫ K =
          (r ≫ (β_ A₁ A₂).hom ▷ E ≫ (α_ A₂ A₁ E).hom) ≫ t ▷ (A₁ ⊗ E) ≫
            ((α_ B₂ A₁ E).inv ≫ (β_ A₁ B₂).inv ▷ E ≫ (g₁ ▷ B₂) ▷ E ≫ K) := by
        intro t
        rw [tensorHom_def', h0]
        simp only [comp_whiskerRight, Category.assoc]
        monoidal
      rw [h, h]
      exact O.le_homDistFun _ _ _ _ _

end StateObs

end CatCrypt.Crypto
