/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDouble
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The changes of cost model of the workspace

The grading of the time certificates, the changes of model from D to the certificates
(lax, not oplax), from the certificates to the query cost, and from the certificates to the
system costs (oplax, not lax), and the models as objects of the double category.

## Main definitions

* `spKleisliTimeGrading`, `dToCert`, `certToQuery`, `queryToCert`, `sizedToTime`,
  `certToSys`: the gradings and the changes of model.
* `dModel`, `certModel`, `queryModel`, `sysModel`: the models as objects.

## Main results

* `dToCert_lax`, `not_dToCert_oplax`, `certToSys_oplax`, `not_certToSys_lax`.
* `sq_dToCert`, `sq_certToSys`, `sq_certToQuery`: squares between the models.
-/

@[expose] public section

set_option autoImplicit false

universe t u v w u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

namespace CatCrypt.Crypto

open CategoryTheory

/-! ## 5. The changes of model of the workspace -/

section Instances

open CatCrypt.Core CatCrypt.Complexity.D UCMonad UCTransparent UCCostSys

/-- The grading of `KleisliCat SPComp` by the time certificates `SPKleisliTime`: identities at
`0`, the bounds add with no overhead. -/
noncomputable def spKleisliTimeGrading : CostGrading (KleisliCat SPComp) ℕ where
  Costed f t := SPKleisliTime f t
  unit := 0
  overhead := 0
  mono h hle := h.mono hle
  id_mem _ := SPKleisliTime.pureMap id
  comp_mem hf hg := by
    have h := hf.bind hg
    exact h

/-- **From D to the time certificates.** The inclusion of the D arrows, with the grade map
`n ↦ n + OT.time * n` (`TimeAdm.spKleisliTime`). -/
noncomputable def dToCert {O : CTree.Oracle} (OT : CostedOracle O) :
    GradingHom (timeAdmGrading O) spKleisliTimeGrading where
  F := inducedFunctor _
  φ n := n + OT.time * n
  mono _ _ h := Nat.add_le_add h (Nat.mul_le_mul_left _ h)
  map_costed h := TimeAdm.spKleisliTime OT h

/-- **From the time certificates to the query cost.** The identity functor and the identity of
grades (`spKleisliTime_iff_costBounded`). -/
noncomputable def certToQuery : GradingHom spKleisliTimeGrading (costModelGrading SPComp) where
  F := 𝟭 _
  φ := _root_.id
  mono := monotone_id
  map_costed h := (spKleisliTime_iff_costBounded _ _).1 h

/-- From the query cost to the time certificates: the converse of `certToQuery`. -/
noncomputable def queryToCert : GradingHom (costModelGrading SPComp) spKleisliTimeGrading where
  F := 𝟭 _
  φ := _root_.id
  mono := monotone_id
  map_costed h := (spKleisliTime_iff_costBounded _ _).2 h

/-- Forgetting the size: from the sized D grading to the D grading. -/
noncomputable def sizedToTime (O : CTree.Oracle) :
    GradingHom (sizedTimeAdmGrading O) (timeAdmGrading O) where
  F := 𝟭 _
  φ := Prod.fst
  mono _ _ h := h.1
  map_costed h := sizedTimeAdmGrading_costed_timeAdm O h

/-- The one-state system of a Kleisli arrow. -/
noncomputable def statelessSys {α β : Type} (f : α → SPComp β) : Sys Unit α β :=
  ⟨(), fun _ e => SPComp.bind (f e) fun r => SPComp.pure ((), r)⟩

/-- The step of the one-state system of a composite and the step of the cascade of the
one-state systems agree along the map of states `fun _ => ((), ())`. -/
theorem statelessSys_comp_step {α β γ : Type} (f : α → SPComp β) (g : β → SPComp γ) (e : α) :
    ((((f e).bind g).bind fun r => SPComp.pure ((), r)).bind
        fun a : Unit × γ => SPComp.pure (((), ()), a.2)) =
      ((f e).bind fun r => SPComp.pure ((), r)).bind fun q : Unit × β =>
        ((g q.2).bind fun r => SPComp.pure ((), r)).bind
          fun a : Unit × γ => SPComp.pure ((q.1, a.1), a.2) := by
  simp only [SPComp.bind_assoc, SPComp.pure_bind]

/-- The functor from Kleisli arrows to one-state systems. -/
noncomputable def statelessFunctor : KleisliCat SPComp ⥤ SysCat where
  obj α := ⟨α⟩
  map f := ⟦⟨Unit, statelessSys f⟩⟧
  map_id α := by
    rw [SysCat.id_eq_homOfFun]
    refine congrArg (Quotient.mk _) (congrArg (SysObj.mk Unit) (congrArg (Sys.mk ()) ?_))
    funext t e
    exact SPComp.pure_bind _ _
  map_comp f g := by
    refine Quotient.sound (Sys.StepMapOn.of_step (fun _ => ((), ())) rfl fun t e => ?_).stepEq
    rw [Sys.seq_step]
    exact statelessSys_comp_step f g e

/-- **From the time certificates to the systems.** The one-state system of a Kleisli arrow, with
the grade map `t ↦ (t, 0)` (`CostCert.ofKleisliCert` at the state `Unit`). -/
noncomputable def certToSys : GradingHom spKleisliTimeGrading sysCostGrading.toCostGrading where
  F := statelessFunctor
  φ t := (t, 0)
  mono _ _ h := ⟨h, le_rfl⟩
  map_costed {X Y f g} h := by
    obtain ⟨k, hk⟩ := spKleisliTime_iff.1 h
    exact ⟨_, rfl, ⟨(CostCert.ofKleisliCert ()
      ((k.comap Prod.snd).bind (SPKleisliCert.pureMap fun r => ((), r)))).mono hk le_rfl⟩⟩

/-- The change of model from D to the time certificates is lax: composing the certificates
costs at most the certificate of the D composite. -/
theorem dToCert_lax {O : CTree.Oracle} (OT : CostedOracle O) : (dToCert OT).Lax := by
  refine ⟨Nat.zero_le _, fun g g' => ?_⟩
  simp only [dToCert, timeAdmGrading, spKleisliTimeGrading]
  grind

/-- The two changes of model between the time certificates and the query cost are mutually
inverse. -/
example : certToQuery.comp queryToCert = GradingHom.id _ ∧
    queryToCert.comp certToQuery = GradingHom.id _ :=
  ⟨rfl, rfl⟩

/-- The change of model from D to the time certificates is not oplax: the D composite pays the
overhead `3`, the composite of the certificates does not. -/
theorem not_dToCert_oplax {O : CTree.Oracle} (OT : CostedOracle O) : ¬ (dToCert OT).Oplax := by
  rintro ⟨-, h⟩
  have := h 0 0
  simp [dToCert, timeAdmGrading, spKleisliTimeGrading] at this

/-- The change of model from the time certificates to the systems is oplax: the system of a
composite costs at most the cascade of the systems. -/
theorem certToSys_oplax : certToSys.Oplax := by
  refine ⟨⟨Nat.zero_le _, le_rfl⟩, fun g g' => ⟨?_, ?_⟩⟩ <;>
    simp [certToSys, spKleisliTimeGrading, sysCostGrading]

/-- The change of model from the time certificates to the systems is not lax. -/
theorem not_certToSys_lax : ¬ certToSys.Lax := by
  rintro ⟨-, h⟩
  have := (h 0 0).1
  simp [certToSys, spKleisliTimeGrading, sysCostGrading, CostCert.kSeq] at this

/-- **A D arrow as a costed system.** The composite change of model at one arrow: an arrow with
D time `n` gives a one-state system certified at `(n + OT.time * n, 0)`. -/
theorem costedAt_stateless_of_timeAdm {O : CTree.Oracle} (OT : CostedOracle O) {X Y : DKleisli}
    {f : X ⟶ Y} {n : ℕ} (h : (timeAdmGrading O).Costed f n) :
    costedAt (n + OT.time * n) 0 (statelessFunctor.map f.hom) :=
  ((dToCert OT).comp certToSys).map_costed h

/-- A path of D arrows that meets its D times composes, in the systems, to a morphism costed at
the grade folded over the cascade of the one-state systems. -/
theorem dPath_costed {O : CTree.Oracle} (OT : CostedOracle O) {X Y : GQuiv DKleisli ℕ}
    (p : Quiver.Path X Y) (h : (timeAdmGrading O).Meets p) :
    sysCostGrading.Costed (((dToCert OT).comp certToSys).F.map (GQuiv.eval p))
      (sysCostGrading.fold (((dToCert OT).comp certToSys).edge.mapPath p)) :=
  (DSq.ofMap ((dToCert OT).comp certToSys) p).adequacy h

/-- The same morphism is costed at the system grade of the certificate of the D composite. -/
theorem dPath_costed_collapse {O : CTree.Oracle} (OT : CostedOracle O) {X Y : GQuiv DKleisli ℕ}
    (p : Quiver.Path X Y) (h : (timeAdmGrading O).Meets p) :
    sysCostGrading.Costed (((dToCert OT).comp certToSys).F.map (GQuiv.eval p))
      (sysCostGrading.unit + ((dToCert OT).comp certToSys).φ ((timeAdmGrading O).fold p) +
        sysCostGrading.overhead) :=
  (DSq.collapse ((dToCert OT).comp certToSys) p).adequacy h

/-! ### The models as objects of one double category -/

/-- The model of D time, in the universes of the systems. -/
noncomputable def dModel (O : CTree.Oracle) : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨DKleisli, ℕ, timeAdmGrading O⟩

/-- The model of the time certificates, in the universes of the systems. -/
noncomputable def certModel : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨KleisliCat SPComp, ℕ, spKleisliTimeGrading⟩

/-- The model of the query cost, in the universes of the systems. -/
noncomputable def queryModel : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨KleisliCat SPComp, ℕ, costModelGrading SPComp⟩

/-- The model of the system certificates. -/
noncomputable def sysModel : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨SysCat, ℕ × ℕ, sysCostGrading.toCostGrading⟩

/-- **The square of `TimeAdm.spKleisliTime`** in the double category: a path of D arrows over
the path of its certificates. -/
theorem sq_dToCert {O : CTree.Oracle} (OT : CostedOracle O) {X Y : GQuiv (dModel O).C ℕ}
    (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨dModel O, X⟩)
      (b := ⟨dModel O, Y⟩) (c := ⟨certModel, (dToCert OT).asSmall.edge.obj X⟩)
      (d := ⟨certModel, (dToCert OT).asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk (dToCert OT).asSmall rfl) (GradedCat.VHom.mk (dToCert OT).asSmall rfl)
      (GradedCat.HHom.mk ((dToCert OT).asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := dModel O) (𝒟 := certModel) (dToCert OT).asSmall p

/-- **The square of `CostCert.ofKleisliCert`** at the state `Unit` in the double category: a
path of certified arrows over the path of their one-state systems. -/
theorem sq_certToSys {X Y : GQuiv certModel.C ℕ} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨certModel, X⟩)
      (b := ⟨certModel, Y⟩) (c := ⟨sysModel, certToSys.asSmall.edge.obj X⟩)
      (d := ⟨sysModel, certToSys.asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk certToSys.asSmall rfl) (GradedCat.VHom.mk certToSys.asSmall rfl)
      (GradedCat.HHom.mk (certToSys.asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := certModel) (𝒟 := sysModel) certToSys.asSmall p

/-- The square of `spKleisliTime_iff_costBounded` in the double category. -/
theorem sq_certToQuery {X Y : GQuiv certModel.C ℕ} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨certModel, X⟩)
      (b := ⟨certModel, Y⟩) (c := ⟨queryModel, certToQuery.asSmall.edge.obj X⟩)
      (d := ⟨queryModel, certToQuery.asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk certToQuery.asSmall rfl) (GradedCat.VHom.mk certToQuery.asSmall rfl)
      (GradedCat.HHom.mk (certToQuery.asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := certModel) (𝒟 := queryModel) certToQuery.asSmall p

end Instances

end CatCrypt.Crypto
