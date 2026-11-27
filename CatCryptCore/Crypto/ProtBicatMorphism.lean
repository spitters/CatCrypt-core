/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Category.ProtBicat
public import CatCryptCore.Crypto.UCMonad.Transformers
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The protocol bicategory functor of a monad morphism

A monad morphism `η : UCMonadMorphism T T'` preserves `pure`, `bind` and `ucMapSum`, so
lifting protocols and simulators along `η` is a strict pseudofunctor
`ProtBicat T ⥤ ProtBicat T'` between the protocol bicategories of `CatCryptCore.Category.ProtBicat`.
It is the identity on objects, sends a protocol `P` to `P.liftM η` and a simulator `θ` to
`θ.liftM η`. Lifting is non-expansive, so approximate factorizations and the distance bound
of horizontal composition transfer along it.

## Main definitions

* `UCMonad.protBicatFunctor`: the strict pseudofunctor induced by `η`.

## Main results

* `liftM_hid`, `liftM_hcomp`: lifting preserves identity and composition of 1-cells;
  `liftM_hid_prot`, `liftM_hcomp_prot` state these on the protocol field.
* `liftM_protMor_id`, `liftM_protMor_comp`: lifting preserves identity and composition of
  2-cells.
* `liftM_wkLeft_sim`, `liftM_wkRight_sim`: lifting commutes with whiskering.
* `approxFact_liftM'`: approximate factorizations transfer at the same grade.
* `sdist_hcomp_liftM`: the distance bound of horizontal composition holds for lifted
  protocols.
-/

@[expose] public section

open scoped ENNReal

set_option autoImplicit false

namespace UCMonad

open CategoryTheory

variable {T T' : Type → Type} [UCMonadMetric T] [UCMonadMetric T']
variable (η : UCMonadMorphism T T')

/-! ## 1-cells -/

/-- Lifting preserves the horizontal identity on the protocol field. -/
theorem liftM_hid_prot (a : Type) (x : a) :
    ((ProtObj.hid (T := T) a).liftM η).prot x = (ProtObj.hid (T := T') a).prot x :=
  η.lift_pure (Sum.inl x)

/-- Lifting preserves horizontal composition on the protocol field. -/
theorem liftM_hcomp_prot {a b c : Type}
    (P : ProtObj T a b) (Q : ProtObj T b c) (x : a) :
    ((P.hcomp Q).liftM η).prot x = ((P.liftM η).hcomp (Q.liftM η)).prot x := by
  simp only [ProtObj.hcomp, ProtObj.liftM, η.lift_bind]
  congr 1; funext z
  rcases z with m | i
  · simp only [η.lift_bind]
    congr 1; funext y
    rcases y with o | j <;> exact η.lift_pure _
  · exact η.lift_pure _

/-- Lifting preserves the horizontal identity. -/
theorem liftM_hid (a : Type) : (ProtObj.hid (T := T) a).liftM η = ProtObj.hid (T := T') a :=
  congrArg (ProtObj.mk Empty) (funext (liftM_hid_prot η a))

/-- Lifting preserves horizontal composition. -/
theorem liftM_hcomp {a b c : Type} (P : ProtObj T a b) (Q : ProtObj T b c) :
    (P.hcomp Q).liftM η = (P.liftM η).hcomp (Q.liftM η) :=
  congrArg (ProtObj.mk (P.iface ⊕ Q.iface)) (funext (liftM_hcomp_prot η P Q))

/-! ## 2-cells -/

/-- Lifting preserves identity 2-cells. -/
theorem liftM_protMor_id {a b : Type} (P : ProtObj T a b) :
    (protMor_id P).liftM η = protMor_id (P.liftM η) :=
  ProtMor.ext (funext η.lift_pure)

/-- Lifting preserves vertical composition of 2-cells. -/
theorem liftM_protMor_comp {a b : Type}
    {P Q R : ProtObj T a b}
    (f : ProtMor P Q) (g : ProtMor Q R) :
    (protMor_comp f g).liftM η = protMor_comp (f.liftM η) (g.liftM η) :=
  ProtMor.ext (funext fun x => η.lift_bind (f.sim x) g.sim)

/-- Lifting commutes with left whiskering at the simulator level. -/
theorem liftM_wkLeft_sim {a b c : Type}
    (P : ProtObj T a b) {Q₁ Q₂ : ProtObj T b c} (θ : ProtMor Q₁ Q₂)
    (x : P.iface ⊕ Q₁.iface) :
    η.lift (UCMonadBase.ucMapSum (T := T) pure θ.sim x) =
    UCMonadBase.ucMapSum (T := T') pure (fun i => η.lift (θ.sim i)) x := by
  simp only [η.lift_ucMapSum, η.lift_pure]

/-- Lifting commutes with right whiskering at the simulator level. -/
theorem liftM_wkRight_sim {a b c : Type}
    {P₁ P₂ : ProtObj T a b} (θ : ProtMor P₁ P₂) (Q : ProtObj T b c)
    (x : P₁.iface ⊕ Q.iface) :
    η.lift (UCMonadBase.ucMapSum (T := T) θ.sim pure x) =
    UCMonadBase.ucMapSum (T := T') (fun i => η.lift (θ.sim i)) pure x := by
  simp only [η.lift_ucMapSum, η.lift_pure]

omit [UCMonadMetric T] in
/-- The simulator of the 2-cell `eqToHom h` is `pure` after transport along `h`. -/
theorem eqToHom_sim {a b : ProtBicat T'} {P Q : a ⟶ b} (h : P = Q) :
    (eqToHom h).sim = fun x => pure (cast (congrArg ProtObj.iface h) x) := by
  subst h; rfl

/-! ## The pseudofunctor -/

/-- The strict pseudofunctor `ProtBicat T ⥤ ProtBicat T'` induced by a monad morphism `η`:
the identity on objects, `ProtObj.liftM η` on 1-cells and `ProtMor.liftM η` on 2-cells. -/
noncomputable def protBicatFunctor : StrictPseudofunctor (ProtBicat T) (ProtBicat T') :=
  StrictPseudofunctor.mk' {
    obj := fun a => a
    map := fun {a b} (P : ProtObj T a b) => (P.liftM η : ProtObj T' a b)
    map₂ := fun θ => ProtMor.liftM θ η
    map₂_id := liftM_protMor_id η
    map₂_comp := liftM_protMor_comp η
    map_id := liftM_hid η
    map_comp := liftM_hcomp η
    map₂_whisker_left := by
      intro a b c P Q₁ Q₂ θ
      apply ProtMor.ext; funext x
      simp only [hom_comp_sim, eqToHom_sim, pure_bind]
      exact (liftM_wkLeft_sim η P θ x).trans (bind_pure _).symm
    map₂_whisker_right := by
      intro a b c P₁ P₂ θ Q
      apply ProtMor.ext; funext x
      simp only [hom_comp_sim, eqToHom_sim, pure_bind]
      exact (liftM_wkRight_sim η θ Q x).trans (bind_pure _).symm
    map₂_left_unitor := by
      intro a b P
      apply ProtMor.ext; funext x
      simp only [hom_comp_sim, eqToHom_sim, pure_bind]
      rcases x with e | i
      · exact e.elim
      · exact η.lift_pure i
    map₂_right_unitor := by
      intro a b P
      apply ProtMor.ext; funext x
      simp only [hom_comp_sim, eqToHom_sim, pure_bind]
      rcases x with i | e
      · exact η.lift_pure i
      · exact e.elim
    map₂_associator := by
      intro a b c d P Q R
      apply ProtMor.ext; funext x
      simp only [hom_comp_sim, eqToHom_sim, pure_bind]
      refine Eq.trans ?_ (bind_pure _).symm
      rcases x with (i | j) | k <;> exact η.lift_pure _ }

/-! ## Distance bounds -/

/-- The lifting preserves approximate factorization bounds.

    Since η is non-expansive, any ε-approximate factorization at level T
    remains ε-approximate at level T'. -/
theorem approxFact_liftM' {a b : Type} {ε : ℝ≥0∞}
    {P Q : ProtObj T a b}
    (h : approxFact ε P Q) :
    approxFact ε (P.liftM η) (Q.liftM η) :=
  approxFact_liftM η h

/-- Horizontal composition of lifted protocols preserves distance bounds.

    If ucSdist π₁ F₁ ≤ ε₁ and ucSdist π₂ F₂ ≤ ε₂ in T, then
    their horizontal compositions in T' (via lifting) have distance at most
    ε₁ + ε₂, assuming the coPPL hypothesis. -/
theorem sdist_hcomp_liftM {a b c : Type} {I₁ I₂ : Type} {ε₁ ε₂ : ℝ≥0∞}
    {π₁ F₁ : a → T (b ⊕ I₁)} {π₂ F₂ : b → T (c ⊕ I₂)}
    (h₁ : UCMonadMetric.ucSdist π₁ F₁ ≤ ε₁)
    (h₂ : UCMonadMetric.ucSdist π₂ F₂ ≤ ε₂)
    (hcoPPL : ∀ (f₁ f₂ : b → T' (c ⊕ I₂)) (g : I₁ → T' I₁),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂) :
    let mk (p : a → T' (b ⊕ I₁)) (q : b → T' (c ⊕ I₂)) :
        a → T' (c ⊕ (I₁ ⊕ I₂)) :=
      fun x => p x >>= fun z => match z with
        | Sum.inl m => q m >>= fun y => match y with
          | Sum.inl o => pure (Sum.inl o)
          | Sum.inr j => pure (Sum.inr (Sum.inr j))
        | Sum.inr i => pure (Sum.inr (Sum.inl i))
    UCMonadMetric.ucSdist
      (mk (fun x => η.lift (π₁ x)) (fun x => η.lift (π₂ x)))
      (mk (fun x => η.lift (F₁ x)) (fun x => η.lift (F₂ x))) ≤ ε₁ + ε₂ :=
  sdist_hcomp
    (UCEmulates_transfer_sdist η h₁)
    (UCEmulates_transfer_sdist η h₂)
    hcoPPL

end UCMonad
