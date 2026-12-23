/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDoubleInst
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Stateful systems as a change of cost model

A stateful Kleisli arrow from `α` to `β` is a system with events `α` and outputs `β`: a
state type, an initial state and a step `St × α → SPComp (St × β)`. Composition takes the
product of the states. Its unit and associativity laws hold up to a relabelling of the states,
so the stateful arrows form a category only after a quotient; with step equivalence as the
quotient, the category is `SysCat`. The model of stateful arrows is `SysCat` graded by the time
certificate of the uncurried step (`sysStepGrading`): identities at `0`, the bounds add with no
overhead under the cascade. The change of model `certToSys` factors through it: the one-state
system of a Kleisli arrow (`certToStep`, strict) followed by the identity functor of `SysCat`
with the grade map `t ↦ (t, 0)` (`stepToSys`, oplax, not lax).

## Main definitions

* `SPKleisliCert.strength`: the certificate of an arrow that carries a second component.
* `sysStepGrading`: the grading of `SysCat` by the time certificates of the steps.
* `stepToSys`: from the step certificates to the system certificates.
* `certToStep`: from the time certificates to the step certificates, along `statelessFunctor`.
* `stepModel`: the model of the step certificates as an object of the double category.

## Main results

* `spKleisliTime_seq_step`: the step of a cascade is certified at the sum of the bounds.
* `certToStep_comp_stepToSys`: `certToSys` is the restriction of `stepToSys` along
  `certToStep`.
* `stepToSys_oplax`, `not_stepToSys_lax`, `certToStep_lax`, `certToStep_oplax`.
* `sq_certToStep`, `sq_stepToSys`: the squares between `certModel`, `stepModel` and
  `sysModel`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CategoryTheory

open CatCrypt.Core UCTransparent UCCostSys

/-- The certificate of an arrow that carries a second component `p.2` past the arrow: the tree
of `f` at `p.1`, with the pair at its leaves; the bound is that of `f`. -/
noncomputable def _root_.CatCrypt.Core.SPKleisliCert.strength {α β γ : Type} {f : α → SPComp β}
    (c : SPKleisliCert f) :
    SPKleisliCert (fun p : α × γ => SPComp.map (fun b => (b, p.2)) (f p.1)) where
  tree p := SPTree.Timed.delay (c.tree p.1).1 ((c.tree p.1).2.bind fun b => (0, .ret (b, p.2)))
  erases p := by
    simp only [SPTree.Timed.delay]
    rw [SPTree.Timed.erase_bind, SPTree.compile_bind, c.erases]
    simp [SPComp.map, SPTree.Timed.erase_ret, SPTree.compile_ret]
  time := c.time
  time_le p := by
    have h1 := SPTree.Timed.bind_ret_stepTime_le (c.tree p.1) (fun b => (b, p.2))
    have h2 := c.time_le p.1
    simp only [SPTree.Timed.stepTime_delay]
    omega
  timeBdd p := SPTree.Timed.TimeBdd.bind (T := 0) (c.timeBdd p.1) (fun _ => SPTree.Timed.timeBdd_ret _)
    (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])

/-- The time predicate of an arrow that carries a second component. -/
theorem _root_.CatCrypt.Core.SPKleisliTime.strength {α β γ : Type} {f : α → SPComp β} {t : ℕ}
    (h : SPKleisliTime f t) :
    SPKleisliTime (fun p : α × γ => SPComp.map (fun b => (b, p.2)) (f p.1)) t := by
  obtain ⟨c, hc⟩ := spKleisliTime_iff.1 h
  exact spKleisliTime_iff.2 ⟨c.strength, hc⟩

/-- The time predicate of a precomposite with a function. -/
theorem _root_.CatCrypt.Core.SPKleisliTime.comap {α β γ : Type} {f : α → SPComp β} {t : ℕ}
    (h : SPKleisliTime f t) (g : γ → α) : SPKleisliTime (fun a => f (g a)) t := by
  obtain ⟨c, hc⟩ := spKleisliTime_iff.1 h
  exact spKleisliTime_iff.2 ⟨c.comap g, hc⟩

/-- **The step of a cascade.** If the uncurried steps of `A` and `B` are certified at `s` and
`t`, the uncurried step of their cascade is certified at `s + t`. -/
theorem spKleisliTime_seq_step {α β γ : Type} {A : SysObj α β} {B : SysObj β γ} {s t : ℕ}
    (hA : SPKleisliTime (fun p : A.St × α => A.sys.step p.1 p.2) s)
    (hB : SPKleisliTime (fun p : B.St × β => B.sys.step p.1 p.2) t) :
    SPKleisliTime (fun p : (A.St × B.St) × α => (A.sys.seq B.sys).step p.1 p.2) (s + t) := by
  have h := (((hA.strength (γ := B.St)).comap
    (fun x : (A.St × B.St) × α => ((x.1.1, x.2), x.1.2))).bind
    ((hB.strength (γ := A.St)).comap
      (fun y : (A.St × β) × B.St => ((y.2, y.1.2), y.1.1)))).bind
    (SPKleisliTime.pureMap fun z : (B.St × γ) × A.St => ((z.2, z.1.1), z.1.2))
  rw [Nat.add_zero] at h
  convert h using 2 with x
  simp only [Sys.seq_step, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The grading of `SysCat` by the time certificates of the steps: a morphism is costed at `t`
when it has a representative whose uncurried step is certified at `t`. Identities at `0`, the
bounds add under the cascade with no overhead. -/
noncomputable def sysStepGrading : CostGrading SysCat ℕ where
  Costed {X Y} f t := ∃ A : SysObj X.P Y.P, (⟦A⟧ : X ⟶ Y) = f ∧
    SPKleisliTime (fun p : A.St × X.P => A.sys.step p.1 p.2) t
  unit := 0
  overhead := 0
  mono h hle := by
    obtain ⟨A, hA, h⟩ := h
    exact ⟨A, hA, h.mono hle⟩
  id_mem X := ⟨⟨Unit, Sys.ofFun id⟩, rfl, SPKleisliTime.pureMap fun p : Unit × X.P => (p.1, p.2)⟩
  comp_mem hf hg := by
    obtain ⟨A, rfl, hA⟩ := hf
    obtain ⟨B, rfl, hB⟩ := hg
    exact ⟨A.seq B, rfl, (spKleisliTime_seq_step hA hB).mono (Nat.le_add_right _ _)⟩

/-- **From the step certificates to the system certificates.** The identity functor of `SysCat`
with the grade map `t ↦ (t, 0)` (`CostCert.ofKleisliCert` at the initial state). -/
noncomputable def stepToSys : GradingHom sysStepGrading sysCostGrading.toCostGrading where
  F := 𝟭 _
  φ t := (t, 0)
  mono _ _ h := ⟨h, le_rfl⟩
  map_costed {X Y f g} h := by
    obtain ⟨A, rfl, h⟩ := h
    obtain ⟨k, hk⟩ := spKleisliTime_iff.1 h
    exact ⟨A, rfl, ⟨(CostCert.ofKleisliCert A.sys.init k).mono hk le_rfl⟩⟩

/-- **From the time certificates to the step certificates.** The one-state system of a Kleisli
arrow (`statelessFunctor`), with the identity of grades. -/
noncomputable def certToStep : GradingHom spKleisliTimeGrading sysStepGrading where
  F := statelessFunctor
  φ := _root_.id
  mono := monotone_id
  map_costed {_ _ f _} h :=
    ⟨⟨Unit, statelessSys f⟩, rfl, ((h.comap Prod.snd).bind
      (SPKleisliTime.pureMap fun r => ((), r))).mono (Nat.le_of_eq (Nat.add_zero _))⟩

/-- **Restriction.** The change of model `certToSys` is the one-state system of a Kleisli arrow
followed by the change of model of the step certificates. -/
theorem certToStep_comp_stepToSys : certToStep.comp stepToSys = certToSys := rfl

/-- The change of model from the step certificates to the systems is oplax: the system of a
cascade costs at most the cascade of the certificates. -/
theorem stepToSys_oplax : stepToSys.Oplax := by
  refine ⟨⟨Nat.zero_le _, le_rfl⟩, fun g g' => ⟨?_, ?_⟩⟩ <;>
    simp [stepToSys, sysStepGrading, sysCostGrading]

/-- The change of model from the step certificates to the systems is not lax: the identity
system is certified at `(1, 0)`, the image of the unit grade is `(0, 0)`. -/
theorem not_stepToSys_lax : ¬ stepToSys.Lax := by
  rintro ⟨h, -⟩
  have := h.1
  simp [stepToSys, sysStepGrading, sysCostGrading] at this

/-- The change of model from the time certificates to the step certificates is lax. -/
theorem certToStep_lax : certToStep.Lax :=
  ⟨le_rfl, fun _ _ => le_rfl⟩

/-- The change of model from the time certificates to the step certificates is oplax. -/
theorem certToStep_oplax : certToStep.Oplax :=
  ⟨le_rfl, fun _ _ => le_rfl⟩

/-! ### The model of the step certificates as an object of the double category -/

/-- The model of the step certificates, in the universes of the systems. -/
noncomputable def stepModel : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨SysCat, ℕ, sysStepGrading⟩

/-- **The square of the one-state system** in the double category: a path of certified arrows
over the path of their one-state systems, graded by the certificates of the steps. -/
theorem sq_certToStep {X Y : GQuiv certModel.C ℕ} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨certModel, X⟩)
      (b := ⟨certModel, Y⟩) (c := ⟨stepModel, certToStep.asSmall.edge.obj X⟩)
      (d := ⟨stepModel, certToStep.asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk certToStep.asSmall rfl) (GradedCat.VHom.mk certToStep.asSmall rfl)
      (GradedCat.HHom.mk (certToStep.asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := certModel) (𝒟 := stepModel) certToStep.asSmall p

/-- **The square of `CostCert.ofKleisliCert`** in the double category: a path of systems with
certified steps over the same path graded by the system certificates. -/
theorem sq_stepToSys {X Y : GQuiv stepModel.C ℕ} (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨stepModel, X⟩)
      (b := ⟨stepModel, Y⟩) (c := ⟨sysModel, stepToSys.asSmall.edge.obj X⟩)
      (d := ⟨sysModel, stepToSys.asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk stepToSys.asSmall rfl) (GradedCat.VHom.mk stepToSys.asSmall rfl)
      (GradedCat.HHom.mk (stepToSys.asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := stepModel) (𝒟 := sysModel) stepToSys.asSmall p

end CatCrypt.Crypto
