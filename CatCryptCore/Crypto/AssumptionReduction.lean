/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCConstruction

/-!
# Reductions between named assumptions

A security theorem of a game bounds the advantage of each adversary against the game by a finite
sum of advantages of reduced adversaries against named assumptions and statistical terms. This
file states such a bound as a record: an `AssumptionReduction G A` gives, for each adversary
against the assumption `G`, a multiset of challenges over the family `A`
(`UCConstruction.Challenge`) whose errors bound its advantage. The command `#demands` prints
the challenges of a reduction at an adversary.

Game bounds often average the advantage of a reduced adversary over coins of the reduction: a
weighted sum `∑' j, w j * err (B j)`. The assumption `avgAssumption A J w` names such a term:
its adversaries are the families of multisets of challenges indexed by `J`, and the error of a
family is the `w`-weighted sum of the errors of its members. It is the weighted analogue of the
supremum assumption of quantum constructions.

## Main definitions

* `AssumptionReduction`: the challenges of each adversary against an assumption, with the bound.
* `AssumptionReduction.refl`: the reduction of an assumption of a family to itself.
* `avgAssumption`: the weighted sum of a family of demands, as an assumption.

## Main results

* `AssumptionReduction.err_le_sum`: the advantage of an adversary is at most the sum of the
  errors of its challenges.
* `avgAssumption_err`, `avgAssumption_err_singleton`: the error of a family against an averaging
  assumption is the weighted sum of the errors of its members.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCConstruction

open scoped ENNReal

universe u v w

/-! ## Reductions -/

section Reduction

variable {κ : Type w} {A : κ → Assumption.{v}}

/-- A reduction from the assumption `G` to the family `A`: the challenges of each adversary
against `G`, whose errors bound its advantage. -/
structure AssumptionReduction (G : Assumption.{u}) (A : κ → Assumption.{v}) where
  /-- The challenges of an adversary against `G`. -/
  demand : G.Adv → Multiset (Challenge A)
  /-- The advantage is at most the sum of the errors of the challenges. -/
  err_le : ∀ B, G.err B ≤ ((demand B).map Challenge.err).sum

/-- The advantage of an adversary is at most the sum of the errors of its challenges. -/
theorem AssumptionReduction.err_le_sum {G : Assumption.{u}} (R : AssumptionReduction G A)
    (B : G.Adv) : G.err B ≤ ((R.demand B).map Challenge.err).sum :=
  R.err_le B

/-- The reduction of an assumption of the family to itself. -/
def AssumptionReduction.refl (A : κ → Assumption.{v}) (i : κ) :
    AssumptionReduction (A i) A where
  demand B := {Challenge.prim i B}
  err_le B := by simp

end Reduction

/-! ## Averaging assumptions -/

section Avg

variable {ι : Type w} {A : ι → Assumption.{u}}

/-- The weighted sum of a family of demands over `J`, as an assumption: its adversaries are the
families of multisets of challenges of `A` indexed by `J`, and the advantage of a family is the
sum over `J` of the sums of the errors of its members, weighted by `wt`. -/
noncomputable def avgAssumption (A : ι → Assumption.{u}) (J : Type) (wt : J → ℝ≥0∞) :
    Assumption.{max u w} where
  Adv := J → Multiset (Challenge A)
  err f := ∑' j, wt j * ((f j).map Challenge.err).sum

/-- The error of a family against an averaging assumption is the weighted sum of the errors of
its members. -/
@[simp, grind =]
theorem avgAssumption_err (J : Type) (wt : J → ℝ≥0∞) (f : J → Multiset (Challenge A)) :
    (avgAssumption A J wt).err f = ∑' j, wt j * ((f j).map Challenge.err).sum := rfl

/-- The error of a family of single reductions `B j` against `A i` under an averaging
assumption is the weighted sum of their advantages. -/
@[simp]
theorem avgAssumption_err_singleton (J : Type) (wt : J → ℝ≥0∞) (i : ι) (B : J → (A i).Adv) :
    (avgAssumption A J wt).err (fun j => {Challenge.prim i (B j)}) =
      ∑' j, wt j * (A i).err (B j) := by
  simp

end Avg

end CatCrypt.Crypto.UCConstruction
