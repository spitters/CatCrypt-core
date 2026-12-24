/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDouble
public import CatCryptCore.Refinement.WRPLevels
public import CatCryptCore.XDijkstra.XCostMonadModelWP
public import CatCryptCore.Refinement.WRPDouble
public import CatCryptCore.Crypto.CostCoreK

/-!
# Cost gradings and refinement squares of weakest preconditions

The tick monad `TickM σ` is a monad level of the refinement squares of `WRPDouble`
(`tickLevel`): its assertions are predicates on the state and the tick counter, and its weakest
precondition is the one of `TickM.instWP`. A cost bound is a triple of this weakest
precondition (`costed_iff_wp`), the grading `costModelGrading (TickM σ)` of the Kleisli
category by `costBounded` read through the level.

The refinement squares and the cost gradings are related as follows.

* Weakest preconditions are strict (`wp_id`, `wp_comp` of `CatLevel`): composites add the
  tick counters exactly. A grading of the Kleisli category maps to the level only when its unit
  grade is `0` and its overhead is `0`, as for `costModelGrading (TickM σ)`; these are the
  identities and composites of `TickArrow`.
* The weakest precondition of an arrow does not depend on the grade at which the arrow is
  costed, so the squares of the cost double category between identity vertical arrows, which
  state that two paths have one composite, are sent to refinement squares of equal programs
  (`tickCostDouble`, `tickCost_sq_iff`, `tickCostDouble_mapH_eq_iff`). The grade of the cost
  double category enters through the grade map `φ` of a change of model, a vertical arrow; a
  change of model carries no relation between the value types of its two models, which a vertical
  arrow of the refinement squares needs, so only identity vertical arrows are mapped.
* In `GradedLevel` a grade is an error between two programs along identity vertical arrows;
  in the cost double category a grade is a cost inside one model, and a vertical arrow changes
  the model. Neither side determines the other without a common assertion lattice. The
  lattice that relates them is the one of this file: cost as a weakest pre-expectation
  of the counter (`costed_iff_wp`, and `ecost_of_costBounded` for the expected cost).

## Main definitions

* `tickLevel`, `tickFamily`: the tick monad as a monad level and as a family of one Kleisli
  level.
* `TickCost`, `TickArrow`: the objects and the graded horizontal arrows of the cost double
  category of the tick Kleisli category with identity vertical arrows, a
  `ThinDoubleCategory`.
* `tickCostDouble`: the thin double functor to the refinement squares of `tickLevel`.
* `TickArrow.toPath`: a graded arrow as a one-edge path of the double category of cost
  gradings.

## Main results

* `costed_iff_wp`: costed at `q` iff the weakest precondition of the tick level bounds the
  counter by `c₀ + q` from `c₀`.
* `tickCost_sq_iff`, `tickCostDouble_mapH_eq_iff`, `tickCost_sq_relax`: squares and images
  see the program of an arrow and not its grade.
* `tickCost_sq_iff_dSq`: the squares of `TickCost` are the squares `DSq` over the identity
  change of model between one-edge paths.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CategoryTheory CatCrypt.XDijkstra CatCrypt.Refinement Std.WP

/-! ## 1. The tick level -/

/-- The monad level of `TickM σ`: assertions on the state and the tick counter, the weakest
precondition of `TickM.instWP`, exact. -/
noncomputable def tickLevel (σ : Type) : WRPDouble.Level.{0, 0, 0, 0} where
  m := TickM σ
  Pred := σ → ℕ → Prop
  E := EStack⟨⟩
  instExact :=
    { wp_pure_le := fun _ _ _ _ _ h => by rw [TickM.wp_apply] at h; exact h
      wp_bind_le := fun x f Q E s c h => by
        simpa only [TickM.wp_apply, TickM.run_bind, Nat.add_assoc] using h }

/-- The family of one Kleisli level of the tick monad. -/
noncomputable abbrev tickFamily (σ : Type) : Unit → WRPLevels.CatLevel :=
  WRPDouble.levels fun _ : Unit => tickLevel σ

/-- The weakest precondition of the tick level at a program: the unfolding of `wpTrans`. -/
theorem tickLevel_tr {σ α β : Type} (f : α → TickM σ β) (Q : β → σ → ℕ → Prop) (E : EStack⟨⟩)
    (x : α) (s : σ) (c : ℕ) :
    ((tickLevel σ).wpTrans f).tr Q E x s c =
      Q (((f x).run s).1.1) (((f x).run s).1.2) (c + ((f x).run s).2) :=
  TickM.wp_apply (f x) Q E s c


/-! ## 2. A cost bound is a weakest precondition triple -/

/-- **A grade is a triple of the tick weakest precondition.** An arrow of the Kleisli category
of `TickM σ` is costed at `q` in the grading by `costBounded` iff at every initial counter
`c₀` the weakest precondition of the tick level, at the postcondition "the counter is at most
`c₀ + q`", holds where the counter is `c₀`. -/
theorem costed_iff_wp {σ α β : Type} (f : α → TickM σ β) (q : ℕ) :
    (costModelGrading (TickM σ)).Costed (X := α) (Y := β) f q ↔
      ∀ (x : α) (c₀ : ℕ) (s : σ) (c : ℕ), c = c₀ →
        ((tickLevel σ).wpTrans f).tr (fun _ _ c' => c' ≤ c₀ + q) ⟨⟩ x s c := by
  change UCMonad.costBounded q f ↔ _
  rw [TickM.costBounded_iff_run]
  refine ⟨fun h x c₀ s c hc => ?_, fun h x s => ?_⟩
  · subst hc
    rw [tickLevel_tr]
    exact Nat.add_le_add_left (h x s) c
  · have := h x 0 s 0 rfl
    simpa [tickLevel_tr] using this


/-! ## 3. Cost squares between identity verticals -/

/-- The objects of the cost double category of the tick Kleisli category: value types. -/
structure TickCost (σ : Type) where
  /-- The value type. -/
  as : Type

/-- A horizontal arrow: an arrow of the Kleisli category of `TickM σ` with a grade that
bounds its ticks. Identities have grade `0` and grades add under composition, as in the
grading `costModelGrading (TickM σ)`, which has no overhead. -/
@[ext]
structure TickArrow (σ : Type) (X Y : Type) where
  /-- The arrow. -/
  fn : X → TickM σ Y
  /-- The grade. -/
  grade : ℕ
  /-- The arrow is costed at the grade. -/
  costed : UCMonad.costBounded grade fn

/-- The vertical category: only identities, so a vertical arrow is an equality. -/
instance (σ : Type) : Category (TickCost σ) where
  Hom a c := PLift (a = c)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The horizontal category: graded arrows of `TickM σ`. -/
instance (σ : Type) : Category (Hor (TickCost σ)) where
  Hom a b := TickArrow σ (Hor.as a).as (Hor.as b).as
  id a := ⟨fun x => pure x, 0, UCMonad.costBounded_pure⟩
  comp f g := ⟨fun x => f.fn x >>= g.fn, f.grade + g.grade,
    UCMonad.costBounded_bind f.costed g.costed⟩
  id_comp f := by
    refine TickArrow.ext ?_ (Nat.zero_add _)
    funext x
    exact pure_bind _ _
  comp_id f := by
    refine TickArrow.ext ?_ (Nat.add_zero _)
    funext x
    exact bind_pure _
  assoc f g h := by
    refine TickArrow.ext ?_ (Nat.add_assoc _ _ _)
    funext x
    exact bind_assoc _ _ _


/-- **Cost squares between identity verticals.** A square has the same underlying program on
top and at the bottom: the grades of the two sides are not related. -/
instance (σ : Type) : ThinDoubleCategory (TickCost σ) where
  Sq u f g w := HEq u.fn w.fn
  vcomp s t := s.trans t
  hcomp {a b b' c d d' u f g w u' k w'} s s' := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    obtain ⟨rfl⟩ := k
    have h := eq_of_heq s
    have h' := eq_of_heq s'
    exact heq_of_eq (by
      change (fun x => u.fn x >>= u'.fn) = fun x => w.fn x >>= w'.fn
      rw [h, h'])
  vid _ := HEq.rfl
  hid {a c} f := by
    obtain ⟨rfl⟩ := f
    exact HEq.rfl

/-- **The tick weakest precondition as a double functor.** The double category of graded
arrows of `TickM σ` with identity verticals maps to the refinement squares of the tick
level: a graded arrow goes to its weakest precondition transformer. -/
noncomputable def tickCostDouble (σ : Type) :
    ThinDoubleFunctor (TickCost σ) (WRPDouble.Obj fun _ : Unit => tickLevel σ) where
  obj a := ⟨(), a.as⟩
  mapV {a c} f := eqToHom (by obtain ⟨rfl⟩ := f; rfl)
  mapH u := WRPLevels.HHom.mk (i := ()) u.fn
  mapV_id _ := eqToHom_refl _ _
  mapV_comp {a b c} f g := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    simp
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  map_sq {a b c d u f g w} s := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    have h := eq_of_heq s
    simp only [eqToHom_refl]
    rw [← h]
    exact WRPLevels.Sq.vid _


/-! ## 4. What the functor sees -/

/-- A square between identity verticals holds iff the two graded arrows have the same program;
the grades are not compared. -/
theorem tickCost_sq_iff {σ : Type} {X Y : Type} (u w : TickArrow σ X Y) :
    ThinDoubleCategory.Sq (C := TickCost σ) (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨X⟩) (d := ⟨Y⟩) u
      (𝟙 _) (𝟙 _) w ↔ u.fn = w.fn :=
  heq_iff_eq

/-- The image of a graded arrow depends on its program only: arrows with one program and
different grades have the same weakest precondition. -/
theorem tickCostDouble_mapH_eq_iff {σ : Type} {X Y : Type} (u w : TickArrow σ X Y) :
    (tickCostDouble σ).mapH (a := ⟨X⟩) (b := ⟨Y⟩) u =
      (tickCostDouble σ).mapH (a := ⟨X⟩) (b := ⟨Y⟩) w ↔ u.fn = w.fn := by
  simp only [tickCostDouble]
  exact ⟨WRPLevels.HHom.mk.inj, fun h => by rw [h]⟩

/-- Relaxing the grade of a graded arrow is a square in both directions, and has the same
image. -/
theorem tickCost_sq_relax {σ : Type} {X Y : Type} (u : TickArrow σ X Y) {q : ℕ}
    (h : u.grade ≤ q) :
    ∃ w : TickArrow σ X Y, w.grade = q ∧
      ThinDoubleCategory.Sq (C := TickCost σ) (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨X⟩) (d := ⟨Y⟩) u
        (𝟙 _) (𝟙 _) w ∧
      ThinDoubleCategory.Sq (C := TickCost σ) (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨X⟩) (d := ⟨Y⟩) w
        (𝟙 _) (𝟙 _) u :=
  ⟨⟨u.fn, q, UCMonad.costBounded_mono h u.costed⟩, rfl, HEq.rfl, HEq.rfl⟩

/-- A vertical arrow of the cost double category of the tick monad is an equality: there is at
most one between two objects, and it is sent to an equality of objects. -/
instance {σ : Type} (a c : TickCost σ) : Subsingleton (a ⟶ c) :=
  ⟨fun f g => by cases f; cases g; rfl⟩

/-- The graded arrows of the tick Kleisli category are the one-edge paths of the double
category of cost gradings, in the grading by `costBounded`. -/
def TickArrow.toPath {σ : Type} {X Y : Type} (u : TickArrow σ X Y) :
    Quiver.Path (⟨KleisliCat.mk (TickM σ) X⟩ : GQuiv (KleisliCat (TickM σ)) ℕ)
      ⟨KleisliCat.mk (TickM σ) Y⟩ :=
  Quiver.Hom.toPath ((u.fn, u.grade) :
    (⟨KleisliCat.mk (TickM σ) X⟩ : GQuiv (KleisliCat (TickM σ)) ℕ) ⟶ ⟨KleisliCat.mk (TickM σ) Y⟩)

/-- The path of a graded arrow meets its grades. -/
theorem TickArrow.meets_toPath {σ : Type} {X Y : Type} (u : TickArrow σ X Y) :
    (costModelGrading (TickM σ)).Meets u.toPath :=
  ⟨trivial, u.costed⟩

/-- The composite of the one-edge path of a graded arrow is its program. -/
theorem TickArrow.eval_toPath {σ : Type} {X Y : Type} (u : TickArrow σ X Y) :
    GQuiv.eval u.toPath = u.fn :=
  funext fun x => pure_bind x u.fn

/-- A square of the tick cost double category is a square `DSq` of the double category of cost
gradings over the identity change of model, between the one-edge paths. -/
theorem tickCost_sq_iff_dSq {σ : Type} {X Y : Type} (u w : TickArrow σ X Y) :
    u.fn = w.fn ↔ DSq (GradingHom.id (costModelGrading (TickM σ))) u.toPath w.toPath := by
  refine ⟨fun h => ⟨?_, fun _ => w.meets_toPath⟩, fun h => ?_⟩
  · exact w.eval_toPath.trans (h.symm.trans u.eval_toPath.symm)
  · exact u.eval_toPath.symm.trans (h.1.symm.trans w.eval_toPath)

end CatCrypt.Crypto
