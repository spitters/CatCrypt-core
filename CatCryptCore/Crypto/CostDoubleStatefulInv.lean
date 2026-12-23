/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDoubleStateful
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Invariant-aware step grades of systems

The system certificates `CostCert` carry an invariant indexed by the number of activations: a
step from a state of `Inv j` costs at most `a + b * j` and leads to states of `Inv (j + 1)`. The
grading `sysCostGrading` of `SysCat` by these certificates has the unit `(1, 0)` and the overhead
`(kSeq, 0)` of the derived costed cascade `Sys.seq.timed`. The costed cascade `cascadeTimed`
composes the two step trees with no added constant, so the same certificates form a grading
`sysInvGrading` with unit and overhead `0`: the certificates with invariant are closed under
cascade at the sum of the grades. The change of model `stepToSys` factors through it:
`stepToInv` (grade map `t ↦ (t, 0)`, lax and oplax) followed by `invToSys` (the identity of
grades, oplax and not lax).

## Main definitions

* `UCCostSys.cascadeTimed`: the costed cascade of two costed systems, with no added constant.
* `UCCostSys.CostCert.cascade`: the certificate of a cascade at the sum of the grades.
* `sysInvGrading`: the grading of `SysCat` by the system certificates with invariant, with unit
  and overhead `0`.
* `stepToInv`, `invToSys`: the changes of model from the step certificates to the certificates
  with invariant, and from these to the system certificates.
* `invModel`: the model of the certificates with invariant as an object of the double category.

## Main results

* `UCCostSys.costedAt_comp_add`, `UCCostSys.costedAt_id_zero`: the certificates with invariant
  are closed under cascade at the sum of the grades, and the identities have the grade `(0, 0)`.
* `stepToInv_comp_invToSys`: `stepToSys` is `stepToInv` followed by `invToSys`.
* `stepToInv_lax`, `stepToInv_oplax`, `invToSys_oplax`, `not_invToSys_lax`.
* `sysInvGrading_costed_counter`: the counter is costed at `(0, 1)`.
* `sq_stepToInv`, `sq_invToSys`: the squares between `stepModel`, `invModel` and `sysModel`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CategoryTheory

open CatCrypt.Core UCTransparent UCCostSys

namespace UCCostSys

variable {τ υ E O P : Type}

/-- The step tree of the costed cascade: the step tree of `A`, then at each leaf the step tree of
`B` on its output, with the pair of states at the leaves; no constant is added. -/
noncomputable def cascadeTree (A : Sys.Timed τ E O) (B : Sys.Timed υ O P) (s : τ × υ) (e : E) :
    ℕ × SPTree.Timed ((τ × υ) × P) :=
  SPTree.Timed.delay (A.stepCost s.1 e) ((A.step s.1 e).bind fun x =>
    SPTree.Timed.delay (B.stepCost s.2 x.2)
      ((B.step s.2 x.2).bind fun y => (0, .ret ((x.1, y.1), y.2))))

/-- The costed cascade of two costed systems, with no added constant. -/
noncomputable def cascadeTimed (A : Sys.Timed τ E O) (B : Sys.Timed υ O P) : Sys.Timed (τ × υ) E P where
  init := (A.init, B.init)
  step s e := (cascadeTree A B s e).2
  stepCost s e := (cascadeTree A B s e).1

/-- The erasure of the step tree of the costed cascade is the step of the cascade of the
erasures. -/
theorem cascadeTree_erase (A : Sys.Timed τ E O) (B : Sys.Timed υ O P) (s : τ × υ) (e : E) :
    (cascadeTree A B s e).2.erase.compile = SPComp.bind (A.step s.1 e).erase.compile fun q =>
      SPComp.map (fun r => ((q.1, r.1), r.2)) (B.step s.2 q.2).erase.compile := by
  simp only [cascadeTree, SPTree.Timed.delay]
  rw [SPTree.Timed.erase_bind, SPTree.compile_bind]
  congr 1
  funext x
  rw [SPTree.Timed.erase_bind, SPTree.compile_bind]
  simp [SPComp.map, SPTree.Timed.erase_ret, SPTree.compile_ret]

/-- The time of the step tree of the costed cascade is at most the sum of bounds on the two
steps. -/
theorem cascadeTree_stepTime_le (A : Sys.Timed τ E O) (B : Sys.Timed υ O P) (s : τ × υ)
    (e : E) {m n : ℕ} (hA : SPTree.Timed.stepTime (A.stepCost s.1 e, A.step s.1 e) ≤ m)
    (hB : ∀ o, SPTree.Timed.stepTime (B.stepCost s.2 o, B.step s.2 o) ≤ n) :
    SPTree.Timed.stepTime (cascadeTree A B s e) ≤ m + n := by
  have hin : ∀ x : τ × O, SPTree.Timed.stepTime (SPTree.Timed.delay (B.stepCost s.2 x.2)
      ((B.step s.2 x.2).bind fun y => (0, .ret ((x.1, y.1), y.2)))) ≤ n := by
    intro x
    have h1 := SPTree.Timed.bind_ret_stepTime_le (B.stepCost s.2 x.2, B.step s.2 x.2)
      (fun y => ((x.1, y.1), y.2))
    have h2 := hB x.2
    rw [SPTree.Timed.stepTime_delay]
    exact le_trans h1 h2
  have h1 := SPTree.Timed.stepTime_bind_le (A.step s.1 e) _ n hin
  rw [cascadeTree, SPTree.Timed.stepTime_delay]
  simp only [SPTree.Timed.stepTime] at hA h1 ⊢
  omega

namespace CostCert

/-- **Cascade with no overhead.** The certificate of the cascade on the costed cascade
`cascadeTimed`: the grades add; the invariant is the conjunction, since each factor is
activated once per activation. -/
noncomputable def cascade {S : Sys τ E O} {T : Sys υ O P} {a b a' b' : ℕ}
    (cS : CostCert S a b) (cT : CostCert T a' b') : CostCert (S.seq T) (a + a') (b + b') where
  timed := cascadeTimed cS.timed cT.timed
  erases := by
    have hiS : S.init = cS.timed.init := congrArg Sys.init cS.erases
    have hiT : T.init = cT.timed.init := congrArg Sys.init cT.erases
    unfold Sys.Timed.Erases
    change Sys.mk (S.init, T.init) (S.seq T).step = _
    congr 1
    · simp [cascadeTimed, hiS, hiT]
    · funext s e
      simp only [cascadeTimed, cascadeTree_erase, cS.erases_step, cT.erases_step, Sys.seq_step]
  Inv i s := cS.Inv i s.1 ∧ cT.Inv i s.2
  bound := by
    obtain ⟨hS0, hS⟩ := cS.bound
    obtain ⟨hT0, hT⟩ := cT.bound
    refine ⟨⟨hS0, hT0⟩, fun i s e hi => ⟨?_, ?_⟩⟩
    · have h := cascadeTree_stepTime_le cS.timed cT.timed s e (hS i s.1 e hi.1).1
        (fun o => (hT i s.2 o hi.2).1)
      simp only [cascadeTimed, Nat.add_mul] at h ⊢
      grind
    · simp only [cascadeTimed, cascadeTree, SPTree.Timed.delay]
      apply SPTree.Timed.allRet_bind_of
      apply SPTree.Timed.allRet_mono _ _ (hS i s.1 e hi.1).2
      intro x hx
      apply SPTree.Timed.allRet_bind_of
      exact SPTree.Timed.allRet_mono (fun y hy => ⟨hx, hy⟩) _ (hT i s.2 x.2 hi.2).2
  timeBdd i s e hi := by
    simp only [cascadeTimed, cascadeTree, SPTree.Timed.delay]
    refine SPTree.Timed.TimeBdd.bind (T := a' + b' * i) (cS.timeBdd i s.1 e hi.1)
      (fun x => SPTree.Timed.timeBdd_bind_ret (cT.timeBdd i s.2 x.2 hi.2) _ _
        (C := 0) fun _ => le_rfl) fun x => ?_
    have h1 := SPTree.Timed.bind_ret_stepTime_le
      (cT.timed.stepCost s.2 x.2, cT.timed.step s.2 x.2) (fun y => ((x.1, y.1), y.2))
    have h2 := (cT.bound.2 i s.2 x.2 hi.2).1
    simp only [SPTree.Timed.stepTime] at h1 h2 ⊢
    omega

end CostCert

/-- A composite of morphisms with certificates at `(a, b)` and `(a', b')` has a certificate at
`(a + a', b + b')`. -/
theorem costedAt_comp_add {X Y Z : SysCat} {f : X ⟶ Y} {g : Y ⟶ Z} {a b a' b' : ℕ}
    (hf : costedAt a b f) (hg : costedAt a' b' g) : costedAt (a + a') (b + b') (f ≫ g) := by
  obtain ⟨A, rfl, ⟨cA⟩⟩ := hf
  obtain ⟨B, rfl, ⟨cB⟩⟩ := hg
  exact ⟨A.seq B, rfl, ⟨cA.cascade cB⟩⟩

/-- The identities have a certificate at `(0, 0)`. -/
theorem costedAt_id_zero (X : SysCat) : costedAt 0 0 (𝟙 X) :=
  stepToSys.map_costed (sysStepGrading.id_mem X)

end UCCostSys

/-- **The grading of `SysCat` by the system certificates with invariant, with no overhead.**
A morphism is costed at `(a, b)` when it has a representative with a certificate `CostCert` at
`(a, b)`: from a state of the invariant `Inv j` a step costs at most `a + b * j` and leads to
states of `Inv (j + 1)`. Identities at `0`, the grades add under the cascade. -/
noncomputable def sysInvGrading : CostGrading SysCat (ℕ × ℕ) where
  Costed f g := costedAt g.1 g.2 f
  unit := 0
  overhead := 0
  mono h hle := sysCostGrading.mono h hle
  id_mem X := costedAt_id_zero X
  comp_mem hf hg := by
    have h := costedAt_comp_add hf hg
    exact h

/-- **From the step certificates to the certificates with invariant.** The identity functor of
`SysCat` with the grade map `t ↦ (t, 0)` (`CostCert.ofKleisliCert` at the initial state). -/
noncomputable def stepToInv : GradingHom sysStepGrading sysInvGrading where
  F := 𝟭 _
  φ t := (t, 0)
  mono _ _ h := ⟨h, le_rfl⟩
  map_costed h := stepToSys.map_costed h

/-- **From the certificates with invariant to the system certificates.** The identity functor of
`SysCat` with the identity of grades. -/
noncomputable def invToSys : GradingHom sysInvGrading sysCostGrading.toCostGrading where
  F := 𝟭 _
  φ := _root_.id
  mono := monotone_id
  map_costed h := h

/-- **Factorisation.** `stepToSys` is `stepToInv` followed by `invToSys`. -/
theorem stepToInv_comp_invToSys : stepToInv.comp invToSys = stepToSys := rfl

/-- The change of model from the step certificates to the certificates with invariant is
lax. -/
theorem stepToInv_lax : stepToInv.Lax := by
  refine ⟨le_rfl, fun g g' => ?_⟩
  simp [stepToInv, sysStepGrading, sysInvGrading]

/-- The change of model from the step certificates to the certificates with invariant is
oplax. -/
theorem stepToInv_oplax : stepToInv.Oplax := by
  refine ⟨le_rfl, fun g g' => ?_⟩
  simp [stepToInv, sysStepGrading, sysInvGrading]

/-- The change of model from the certificates with invariant to the system certificates is
oplax: the unit `(1, 0)` and the overhead `(kSeq, 0)` of the system certificates bound those of
the costed cascade. -/
theorem invToSys_oplax : invToSys.Oplax := by
  refine ⟨?_, fun g g' => ?_⟩ <;>
    simp [invToSys, sysInvGrading, sysCostGrading]

/-- The change of model from the certificates with invariant to the system certificates is not
lax: the image of the unit grade is `(0, 0)`, the unit of the system certificates `(1, 0)`. -/
theorem not_invToSys_lax : ¬ invToSys.Lax := by
  rintro ⟨h, -⟩
  simp [invToSys, sysInvGrading, sysCostGrading] at h

/-- The counter morphism is costed at `(0, 1)` by the grading with invariant, a grade with a
positive growth constant. -/
theorem sysInvGrading_costed_counter :
    sysInvGrading.Costed (⟦⟨ℕ, counter⟩⟧ : (⟨Unit⟩ : SysCat) ⟶ ⟨ℕ⟩) (0, 1) :=
  ⟨_, rfl, ⟨counterCert⟩⟩

/-! ### The model of the certificates with invariant as an object of the double category -/

/-- The model of the certificates with invariant, in the universes of the systems. -/
noncomputable def invModel : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨SysCat, ℕ × ℕ, sysInvGrading⟩

/-- **The square of `stepToInv`** in the double category: a path of systems with certified
steps over the same path graded by the certificates with invariant. -/
theorem sq_stepToInv {X Y : GQuiv stepModel.C ℕ} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨stepModel, X⟩)
      (b := ⟨stepModel, Y⟩) (c := ⟨invModel, stepToInv.asSmall.edge.obj X⟩)
      (d := ⟨invModel, stepToInv.asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk stepToInv.asSmall rfl) (GradedCat.VHom.mk stepToInv.asSmall rfl)
      (GradedCat.HHom.mk (stepToInv.asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := stepModel) (𝒟 := invModel) stepToInv.asSmall p

/-- **The square of `invToSys`** in the double category: a path of systems graded by the
certificates with invariant over the same path graded by the system certificates. -/
theorem sq_invToSys {X Y : GQuiv invModel.C (ℕ × ℕ)} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨invModel, X⟩)
      (b := ⟨invModel, Y⟩) (c := ⟨sysModel, invToSys.asSmall.edge.obj X⟩)
      (d := ⟨sysModel, invToSys.asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk invToSys.asSmall rfl) (GradedCat.VHom.mk invToSys.asSmall rfl)
      (GradedCat.HHom.mk (invToSys.asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := invModel) (𝒟 := sysModel) invToSys.asSmall p

end CatCrypt.Crypto
