/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPGradedProb
public import CatCryptCore.Refinement.WRPGradedRegistry
public import CatCryptCore.Refinement.WRPGradedInstances
public import CatCryptCore.Refinement.WRPGradedInstancesQuantum
public import CatCryptCore.Refinement.WRPGradedInstancesUC
public import RefinementWP.Step
public import RefinementWP.Tactic

/-!
# Structural steps of graded refinement: `wrp_steps_upto`

A goal that is a square of a graded level registered with `@[graded_level]`
(`WRPGradedRegistry`) is decomposed by the laws of the level: horizontal pasting `hcomp` splits a
composite, the law `id` closes an identical part at grade `0`, and a hypothesis or a registered
instance closes a part at its grade. The grade of the decomposition is computed from the grades of
the parts, and the comparison with the given grade `ε` (the law `mono`) is the last goal, closed
when it holds up to `0` and the associativity and commutativity of `+`. Vertical pasting `vcomp`
chains the hops of a hybrid argument through a list of intermediate programs.

This module registers three levels: `spcompLevel`, at which the goal `RefinesFamilyUpTo G F ε` is
the square `spcompLevel.Sq ε F G`; `channelLevel d`, at which the goal `GSq ε a c` is a square;
and `ucMetricLevel T` for every `UCMonadMetric T`, at which the goal `ucSdist f g ≤ ε` is a
square. At the level of `SPComp` the class `RefinesFamilyUpTo` is a registry of refinements: an
instance, global or local, registers the refinement of an ideal family by a real one up to its
grade.

The tactics mirror `wrp_step` and `wrp_steps` of `RefinementWP.Step` for exact refinement, with
`RefinesCall` replaced by the squares of a graded level.

The expectation weakest precondition of `SPComp` is exact at `pure` and `bind`, so that the rules
of exact sequencing of `RefinementWP.Step` and the weakest-precondition equations of
`RefinementWP.Tactic` apply to `SPComp` as the abstract monad.

## Main definitions

* `instWPMonadExactSPComp`: the expectation weakest precondition of `SPComp` is exact.
* `wrp_upto_registered`: a registered instance, at a grade that it computes.
* `wrp_upto_grade`: one structural step at a goal whose grade is computed.
* `wrp_steps_upto`: the structural steps repeated at a goal of a given grade.
* `wrp_hybrid_upto [M₁, …, Mₙ]`: the hops of a hybrid argument from `F` through `M₁, …, Mₙ`
  down to `G`, each decomposed by the structural steps.

## Main results

* `RefinesFamilyUpTo.of_le`: a square of a computed grade is a square of every larger grade.
* `Examples.two_calls`, `Examples.two_calls_mid`, `Examples.hybrid_three`,
  `Examples.two_calls_gameAdvBoundC`: two calls replaced by their ideal versions, the same around
  an identical middle part, a three-step hybrid, and the game bound of the first by instance
  search.
* `Examples.channel_two_steps`, `Examples.channel_hybrid_three`: two channel refinements
  sequenced, and a three-hop chain of channel refinements.
* `Examples.uc_hybrid_three`, `Examples.uc_two_steps`: a hybrid of three Kleisli morphisms of a
  UC monad with a metric, and two Kleisli composites.

## Search words

graded refinement, approximate refinement, structural tactic, registry of refinements, hybrid
argument, game hop, Kleisli sequencing, statistical distance, graded level, quantum channel
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPUpToStep

open CatCrypt.Core CatCrypt.Prob CatCrypt.Relational CatCrypt.Unary CatCrypt.Crypto
  CatCrypt.Refinement.WRP CatCrypt.Refinement.WRPGradedProb RefinementWP Std.WP
  CatCrypt.Refinement.WRPGradedInstances
open scoped ENNReal

attribute [graded_level] spcompLevel channelLevel ucMetricLevel

/-! ## Exactness of the expectation weakest precondition -/

/-- The expectation weakest precondition of `SPComp` is exact at `pure` and at `bind`: `wpEF`
is a monad morphism (`wpEF_pure`, `wpEF_bind`). -/
instance instWPMonadExactSPComp : WPMonadExact SPComp where
  wp_pure_le x post e := fun h => by
    simp only [wp_eq_wpEF]
    exact (wpEF_pure x post e h).le
  wp_bind_le c f post e := fun h => by
    simp only [wp_eq_wpEF]
    exact (wpEF_bind c f post e h).le

/-! ## The rules -/

variable {I J O : Type} {ε ε' : ℝ≥0∞}

/-- A square of a computed grade `ε'` is a square of every grade `ε ≥ ε'`. -/
theorem _root_.CatCrypt.Refinement.WRP.RefinesFamilyUpTo.of_le {G F : I → SPComp O}
    (hε : ε' ≤ ε) (h : RefinesFamilyUpTo G F ε') : RefinesFamilyUpTo G F ε :=
  h.mono hε

end CatCrypt.Refinement.WRPUpToStep

end

/-! ## The tactic -/

public meta section

namespace CatCrypt.Refinement.WRPUpToStep

open Lean Meta Elab Tactic

/-- `wrp_upto_registered` closes a square of a registered graded level by a registered instance,
global or local, whose programs match the goal up to reducible unfolding; the grade may be a
metavariable, which the instance assigns. Global instances are taken from the instance index in
order of priority, and their instance arguments are found by instance search. At the level of
`SPComp` the instances are those of the class `RefinesFamilyUpTo`. -/
syntax (name := wrpUpToRegistered) "wrp_upto_registered" : tactic

/-- The elaborator of `wrp_upto_registered`. -/
@[tactic wrpUpToRegistered]
def evalWrpUpToRegistered : Tactic := fun _ => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let s ← saveState
  let some _ ← WRPGradedRegistry.recognize? ty |
    throwError "wrp_upto_registered: expected a square of a registered graded level"
  s.restore
  let cands ← withReducible <| (← getGlobalInstancesIndex).getUnify ty
  let cands := cands.insertionSort fun a b => a.priority > b.priority
  for c in cands do
    let s ← saveState
    try
      let e ← match c.globalName? with
        | some n => mkConstWithFreshMVarLevels n
        | none => pure c.val
      let gs ← withReducible <| g.apply e
      if gs.isEmpty then
        replaceMainGoal []
        return
      s.restore
    catch _ => s.restore
  throwError "wrp_upto_registered: no registered instance for{indentExpr ty}"

/-- One structural step at a square of a registered graded level whose grade is computed: a
hypothesis, a registered instance, the law `id`, or the law `hcomp`. -/
syntax (name := wrpUpToGrade) "wrp_upto_grade" : tactic

macro_rules
  | `(tactic| wrp_upto_grade) =>
    `(tactic| first
      | with_reducible assumption
      | wrp_upto_registered
      | wrp_upto_refl
      | wrp_upto_hcomp
      | fail "wrp_upto_grade: no rule")

/-- The comparison `e ≤ ε` of the computed grade with the given one, closed when it holds up to
`0` and the associativity and commutativity of `+`, left otherwise. -/
syntax (name := wrpUpToArith) "wrp_upto_arith" : tactic

macro_rules
  | `(tactic| wrp_upto_arith) =>
    `(tactic| try (first
      | exact le_rfl
      | (simp only [zero_add, add_zero, add_assoc, le_refl]; done)
      | (apply le_of_eq; ac_rfl)
      | (norm_num; done)))

/-- The repetition of the structural steps at a square of a registered graded level of a given
grade: the law `mono` leaves the grade to the structural steps and compares it at the end. -/
syntax (name := wrpStepsUpTo) "wrp_steps_upto" : tactic

macro_rules
  | `(tactic| wrp_steps_upto) =>
    `(tactic| (
      wrp_upto_mono
      on_goal 2 => (wrp_upto_grade <;> repeat' wrp_upto_grade)
      on_goal 1 => wrp_upto_arith))

/-- The hops of a hybrid argument at a square from `F` down to `H` whose grade is computed,
through the intermediate programs `M₁, …, Mₙ`, by the law `vcomp`. -/
syntax (name := wrpHybridUpToGrade) "wrp_hybrid_upto_grade" " [" term,* "]" : tactic

macro_rules
  | `(tactic| wrp_hybrid_upto_grade []) => `(tactic| repeat' wrp_upto_grade)
  | `(tactic| wrp_hybrid_upto_grade [$M:term]) =>
    `(tactic| (
      wrp_upto_vcomp $M
      on_goal 2 => repeat' wrp_upto_grade
      on_goal 1 => repeat' wrp_upto_grade))
  | `(tactic| wrp_hybrid_upto_grade [$M, $Ms,*]) =>
    `(tactic| (
      wrp_upto_vcomp $M
      on_goal 2 => wrp_hybrid_upto_grade [$Ms,*]
      on_goal 1 => repeat' wrp_upto_grade))

/-- The hybrid argument at a square of a registered graded level of a given grade. -/
syntax (name := wrpHybridUpTo) "wrp_hybrid_upto" " [" term,* "]" : tactic

macro_rules
  | `(tactic| wrp_hybrid_upto [$Ms,*]) =>
    `(tactic| (
      wrp_upto_mono
      on_goal 2 => wrp_hybrid_upto_grade [$Ms,*]
      on_goal 1 => wrp_upto_arith))

end CatCrypt.Refinement.WRPUpToStep

end

/-! ## Examples -/

@[expose] public section

namespace CatCrypt.Refinement.WRPUpToStep.Examples

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Refinement.WRP
  CatCrypt.Refinement.WRPGradedProb
open scoped ENNReal

variable {I J K O : Type} {ε₁ ε₂ ε₃ : ℝ≥0∞}

/-- Two calls, each replaced by its ideal version. -/
theorem two_calls (G₁ F₁ : I → SPComp J) (G₂ F₂ : J → SPComp O)
    [RefinesFamilyUpTo G₁ F₁ ε₁] [RefinesFamilyUpTo G₂ F₂ ε₂] :
    RefinesFamilyUpTo (fun x => G₁ x >>= G₂) (fun x => F₁ x >>= F₂) (ε₁ + ε₂) := by
  wrp_steps_upto

/-- Two calls around an identical middle part. -/
theorem two_calls_mid (G₁ F₁ : I → SPComp J) (M : J → SPComp K) (G₂ F₂ : K → SPComp O)
    [RefinesFamilyUpTo G₁ F₁ ε₁] [RefinesFamilyUpTo G₂ F₂ ε₂] :
    RefinesFamilyUpTo (fun x => G₁ x >>= M >>= G₂) (fun x => F₁ x >>= M >>= F₂)
      (ε₁ + ε₂) := by
  wrp_steps_upto

/-- A three-step hybrid `F → M₁ → M₂ → H`, each hop registered. -/
theorem hybrid_three (H M₂ M₁ F : I → SPComp O)
    [RefinesFamilyUpTo M₁ F ε₁] [RefinesFamilyUpTo M₂ M₁ ε₂] [RefinesFamilyUpTo H M₂ ε₃] :
    RefinesFamilyUpTo H F (ε₁ + ε₂ + ε₃) := by
  wrp_hybrid_upto [M₁, M₂]

/-- The game bound of `two_calls`, by instance search from the square. -/
theorem two_calls_gameAdvBoundC (G₁ F₁ : I → SPComp J) (G₂ F₂ : J → SPComp O)
    [RefinesFamilyUpTo G₁ F₁ ε₁] [RefinesFamilyUpTo G₂ F₂ ε₂] :
    CatCrypt.Crypto.UCConcrete.GameAdvBoundC (fun x => G₁ x >>= G₂) (fun x => F₁ x >>= F₂)
      (fun _ _ => ε₁ + ε₂) := by
  have := two_calls G₁ F₁ G₂ F₂ (ε₁ := ε₁) (ε₂ := ε₂)
  infer_instance

/-- A computation preceded by a step that returns the unit value. -/
noncomputable def delayed (F : I → SPComp O) : I → SPComp O :=
  fun x => SPComp.pure () >>= fun _ => F x

/-- The registered refinement of `F` by `delayed F`, at grade `0`. -/
instance delayed_refines (F : I → SPComp O) : RefinesFamilyUpTo (delayed F) F 0 := by
  have h : delayed F = F := by
    funext x
    simp [delayed]
  rw [h]
  exact refinesFamilyUpTo_refl F

/-- A registered refinement found by instance search inside a sequence. -/
theorem delayed_two_calls (G₁ F₁ : I → SPComp J) (G₂ : J → SPComp O)
    [RefinesFamilyUpTo G₁ F₁ ε₁] :
    RefinesFamilyUpTo (fun x => G₁ x >>= delayed G₂) (fun x => F₁ x >>= G₂) ε₁ := by
  wrp_steps_upto

/-- A part without a registered refinement is left as a goal at the grade that the given bound
leaves for it. -/
theorem two_calls_left (G₁ F₁ : I → SPComp J) (G₂ F₂ : J → SPComp O)
    [RefinesFamilyUpTo G₁ F₁ ε₁] (h : sdist G₂ F₂ ≤ ε₂) :
    RefinesFamilyUpTo (fun x => G₁ x >>= G₂) (fun x => F₁ x >>= F₂) (ε₁ + ε₂) := by
  wrp_steps_upto
  exact refinesFamilyUpTo_of_sdist_le h

/-- The grades of a hybrid compared up to commutativity. -/
theorem hybrid_three_comm (H M₂ M₁ F : I → SPComp O)
    [RefinesFamilyUpTo M₁ F ε₁] [RefinesFamilyUpTo M₂ M₁ ε₂] [RefinesFamilyUpTo H M₂ ε₃] :
    RefinesFamilyUpTo H F (ε₃ + ε₁ + ε₂) := by
  wrp_hybrid_upto [M₁, M₂]

section Channel

open CatCrypt.Quantum CatCrypt.Refinement.WRPGraded

variable {d : ℕ}

/-- Two channel refinements sequenced: the sequence of the bottoms refines the sequence of the
tops up to the sum of the errors. -/
theorem channel_two_steps (a₁ c₁ a₂ c₂ : QComp d Unit) (h₁ : GSq ε₁ a₁ c₁)
    (h₂ : GSq ε₂ a₂ c₂) :
    GSq (ε₁ + ε₂) (a₁ >>= fun _ => a₂) (c₁ >>= fun _ => c₂) := by
  wrp_steps_upto

/-- A three-hop chain of channel refinements `a → b₁ → b₂ → c`. -/
theorem channel_hybrid_three (a b₁ b₂ c : QComp d Unit) (h₁ : GSq ε₁ a b₁) (h₂ : GSq ε₂ b₁ b₂)
    (h₃ : GSq ε₃ b₂ c) :
    GSq (ε₁ + ε₂ + ε₃) a c := by
  wrp_hybrid_upto [b₁, b₂]

end Channel

section UC

open UCMonad

variable {T : Type → Type} [UCMonadMetric T] {α β γ : Type}

/-- A hybrid of three Kleisli morphisms `f → g → h` of a UC monad with a metric, at the sum of the
grades of the hops. -/
theorem uc_hybrid_three (f g h : α → T β) (h₁ : UCMonadMetric.ucSdist f g ≤ ε₁)
    (h₂ : UCMonadMetric.ucSdist g h ≤ ε₂) :
    UCMonadMetric.ucSdist f h ≤ ε₁ + ε₂ := by
  wrp_hybrid_upto [g]

/-- Two Kleisli composites of a UC monad with a metric, at the sum of the grades of the parts. -/
theorem uc_two_steps (f₁ f₂ : α → T β) (g₁ g₂ : β → T γ) (h₁ : UCMonadMetric.ucSdist f₁ f₂ ≤ ε₁)
    (h₂ : UCMonadMetric.ucSdist g₁ g₂ ≤ ε₂) :
    UCMonadMetric.ucSdist (fun a => f₁ a >>= g₁) (fun a => f₂ a >>= g₂) ≤ ε₁ + ε₂ := by
  wrp_steps_upto

end UC

end CatCrypt.Refinement.WRPUpToStep.Examples

end
