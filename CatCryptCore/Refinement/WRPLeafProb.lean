/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import RefinementWP.Leaf
public import CatCryptCore.Refinement.WRPUpToStep
public import CatCryptCore.Refinement.RRelWRPUC
public import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Arms of `wrp_leaf` for graded squares and for refinement of `SPComp` through couplings

A goal that is a square of a graded level registered with `@[graded_level]` (`RefinesFamilyUpTo
G F ε`, a channel square `GSq ε a c`, a UC-metric square `ucSdist f g ≤ ε`) is decomposed by the
structural steps `wrp_steps_upto` of its level. At the level of `SPComp`, a part that the steps
leave is closed by its coupling.

A refinement of `SPComp` programs at the concretization `heapConc SR` follows from a coupling: an
exact coupling gives exact refinement (`refines_of_rHoare`), and a coupling of grade `ε` gives
refinement up to `ε` (`refinesUpTo_of_rHoareApprox`, `RefinesFamilyUpTo.of_rHoareApprox`). The
arms of this module reduce a leaf of these shapes to its coupling and close the coupling by
`catcrypt_auto`. A coupling of grade `ε` is closed as an exact coupling, of grade `0 ≤ ε`, or by a
hypothesis. The arms at `Refines` and `RefinesUpTo` match the goal at reducible transparency, so
that a goal at another concretization fails without unfolding it.

## Main definitions

* `wrp_coupling_approx`: the closing tactic at a coupling `rHoareApprox ε SR c a Ψ`.
* `graded_square`: the test that the goal is a square of a registered graded level.
* The arms of `wrp_leaf` at squares of registered graded levels, and at goals
  `Refines ⊤ (heapConc SR) id c a (retRel R)` and `RefinesUpTo ε P (heapConc SR) id c a (indRel R)`.

## Search words

coupling, graded refinement, graded level, leaf closer, probabilistic refinement, relational Hoare
logic, quantum channel, UC monad
-/

public meta section

namespace CatCrypt.Refinement.WRPLeafProb

/-- `wrp_coupling_approx` closes a goal `rHoareApprox ε SR c a Ψ` by a hypothesis or as an exact
coupling `rHoare SR c a Ψ` closed by `catcrypt_auto`. -/
syntax (name := wrpCouplingApprox) "wrp_coupling_approx" : tactic

macro_rules
  | `(tactic| wrp_coupling_approx) =>
    `(tactic| first
      | assumption
      | (refine CatCrypt.Relational.rHoareApprox_mono_eps zero_le
          (CatCrypt.Relational.rHoareApprox_of_rHoare ?_)
         catcrypt_auto))

/-- `graded_square` succeeds, without changing the goal, when the goal is a square of a level
registered with `@[graded_level]` (`WRPGradedRegistry.recognize?`), and fails otherwise. -/
syntax (name := gradedSquare) "graded_square" : tactic

open Lean Meta Lean.Elab.Tactic in
/-- The elaborator of `graded_square`. -/
@[tactic gradedSquare]
def evalGradedSquare : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    let s ← saveState
    let r ← CatCrypt.Refinement.WRPGradedRegistry.recognize? (← g.getType)
    s.restore
    if r.isNone then
      throwError "graded_square: the goal is not a square of a registered graded level"

/-- The arm of `wrp_leaf` at a square of a registered graded level (`RefinesFamilyUpTo G F ε`,
`GSq ε a c`, `ucSdist f g ≤ ε`): the structural steps of `wrp_steps_upto`, with each part that
they leave closed, as a family of `SPComp`, by its coupling, and otherwise, at the level of
`SPComp`, the coupling of the whole family. -/
macro_rules
  | `(tactic| wrp_leaf) =>
    `(tactic| (
      graded_square
      first
      | (wrp_steps_upto
         all_goals
           (refine CatCrypt.Refinement.WRP.RefinesFamilyUpTo.of_rHoareApprox fun _ => ?_
            wrp_coupling_approx))
      | (refine CatCrypt.Refinement.WRP.RefinesFamilyUpTo.of_rHoareApprox fun _ => ?_
         wrp_coupling_approx)))

/-- The arm of `wrp_leaf` at a refinement `RefinesUpTo ε P (heapConc SR) id c a (indRel R)`: the
coupling of grade `ε`, under every precondition or under the precondition `indRel R₀ x₀ y₀` of a
continuation, which becomes a hypothesis of the coupling. The goal is matched at reducible
transparency, so that a concretization other than `heapConc SR` is not unfolded. -/
macro_rules
  | `(tactic| wrp_leaf) =>
    `(tactic| first
      | ((with_reducible refine CatCrypt.Refinement.WRP.refinesUpTo_of_rHoareApprox ?_ _)
         wrp_coupling_approx)
      | ((with_reducible
            refine CatCrypt.Refinement.WRP.refinesUpTo_indRel_of_rHoareApprox fun _ => ?_)
         wrp_coupling_approx))

/-- The arm of `wrp_leaf` at an exact refinement `Refines ⊤ (heapConc SR) id c a (retRel R)`: the
exact coupling, closed by `catcrypt_auto`. The goal is matched at reducible transparency. -/
macro_rules
  | `(tactic| wrp_leaf) =>
    `(tactic| ((with_reducible refine CatCrypt.Refinement.WRP.refines_of_rHoare ?_)
               catcrypt_auto))

end CatCrypt.Refinement.WRPLeafProb

end

/-! ## Examples -/

@[expose] public section

namespace CatCrypt.Refinement.WRPLeafProb.Examples

open CatCrypt.Core CatCrypt.Relational CatCrypt.Refinement.WRP RefinementWP
open scoped ENNReal

variable {I J O : Type} {ε₁ ε₂ : ℝ≥0∞}

/-- A returned value refines itself, by its exact coupling. -/
theorem refines_pure (x : O) :
    Refines Lean.Order.top (heapConc eqPre) (fun e : ℝ≥0∞ => e) (pure x : SPComp O)
      (pure x : SPComp O) (retRel Eq) := by
  wrp_leaf

/-- A registered call followed by a part whose coupling `catcrypt_auto` proves. -/
theorem refines_call_pure (G₁ F₁ : I → SPComp J) [RefinesFamilyUpTo G₁ F₁ ε₁] :
    RefinesFamilyUpTo (fun x => G₁ x >>= fun y => (pure y >>= fun z => pure z : SPComp J))
      (fun x => F₁ x >>= fun y => pure y) (ε₁ + ε₂) := by
  wrp_leaf

set_option maxHeartbeats 20000 in
-- a lowered budget: the failure of `wrp_leaf` must not unfold the composite concretization
/-- Vertical composition at the composite of two concretizations `heapConc`: the arms of
`wrp_leaf` at `heapConc SR` fail within a small heartbeat budget, without unfolding the
composite, and the rule `RefinesUpTo.vcomp_heapConc` proves the goal. -/
theorem refinesUpTo_vcomp_heapConc {α β γ : Type} {SR₂ SR₁ : RPre} {c : SPComp α}
    {b : SPComp β} {a : SPComp γ} {Q₂ : α → β → Heap → ℝ≥0∞} {Q₁ : β → γ → Heap → ℝ≥0∞}
    (h₁ : RefinesUpTo ε₁ Lean.Order.top (heapConc SR₁) (fun e => e) b a Q₁)
    (h₂ : RefinesUpTo ε₂ Lean.Order.top (heapConc SR₂) (fun e => e) c b Q₂) :
    RefinesUpTo (ε₁ + ε₂) Lean.Order.top ((heapConc SR₂).comp (heapConc SR₁)) (fun e => e) c a
      ((heapConc SR₂).relComp Q₂ Q₁) := by
  fail_if_success wrp_leaf
  exact RefinesUpTo.vcomp_heapConc h₁ h₂

section Channel

open CatCrypt.Quantum CatCrypt.Refinement.WRPGraded

variable {d : ℕ}

/-- Two channel refinements sequenced, a square of the channel level closed by `wrp_leaf`. -/
theorem channel_two_steps (a₁ c₁ a₂ c₂ : QComp d Unit) (h₁ : GSq ε₁ a₁ c₁)
    (h₂ : GSq ε₂ a₂ c₂) :
    GSq (ε₁ + ε₂) (a₁ >>= fun _ => a₂) (c₁ >>= fun _ => c₂) := by
  wrp_leaf

end Channel

section UC

open CatCrypt.Crypto UCMonad

variable {T : Type → Type} [UCMonadMetric T] {α β γ : Type}

/-- Two Kleisli composites of a UC monad with a metric, a square of the UC-metric level closed by
`wrp_leaf`. -/
theorem uc_two_steps (f₁ f₂ : α → T β) (g₁ g₂ : β → T γ)
    (h₁ : UCMonadMetric.ucSdist f₁ f₂ ≤ ε₁) (h₂ : UCMonadMetric.ucSdist g₁ g₂ ≤ ε₂) :
    UCMonadMetric.ucSdist (fun a => f₁ a >>= g₁) (fun a => f₂ a >>= g₂) ≤ ε₁ + ε₂ := by
  wrp_leaf

end UC

end CatCrypt.Refinement.WRPLeafProb.Examples

end
