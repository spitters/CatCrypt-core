/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.PMFUniformDefs

/-!
# Point masses and uniform distributions with compiled code

A signature of the game language (`CvSig`) holds the distribution of the draws at each type beside
the syntax, so compiled code for a checker at a closed signature needs code for that distribution.
`cvPure a` is `PMF.pure a` and `cvUniform α` is `PMF.uniformFintype α`, both by definition and
reducible. Their code is that of `cvPureCode` and `cvUniformCode`, installed by the proved
equalities `cvPure_eq_cvPureCode` and `cvUniform_eq_cvUniformCode` (`@[csimp]`).

The code of `cvUniform α` reads the cardinality of `α` when the mass of a point is evaluated; the
distribution itself is built without evaluating it.

## Main definitions

* `cvPure`, `cvUniform` — the point mass and the uniform distribution of a signature.
* `cvPureCode`, `cvUniformCode` — their compiled forms.

## Main results

* `cvPure_eq_cvPureCode`, `cvUniform_eq_cvUniformCode` — the compiler equations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open scoped ENNReal NNReal

universe u

/-- The point mass at `a`, with the masses `0` and `1` selected by decidable equality. -/
def cvPureCode {α : Type u} [DecidableEq α] (a : α) : PMF α :=
  ⟨fun x => if x = a then 1 else 0, hasSum_ite_eq a 1⟩

/-- The extended nonnegative real `1 / n`, computed from a rational. -/
def cvNatInv (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofNNReal ⟨(((1 : ℚ) / n : ℚ) : ℝ), Rat.cast_nonneg.mpr (by positivity)⟩

/-- On a nonzero natural number, `cvNatInv` is the inverse. -/
theorem cvNatInv_eq_inv {n : ℕ} (hn : n ≠ 0) : cvNatInv n = (n : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (by exact_mod_cast hn)]
  refine congrArg ENNReal.ofNNReal (NNReal.eq ?_)
  simp only [one_div, Rat.cast_inv, Rat.cast_natCast, NNReal.coe_inv, NNReal.coe_natCast]
  rfl

/-- The uniform distribution on a nonempty finite type, with its mass computed from a rational
when it is read. It is neither inlined nor specialized, so that no caller evaluates the
cardinality as a closed term. -/
@[noinline, nospecialize]
def cvUniformCode (α : Type u) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ => cvNatInv (Fintype.card α), by
    have h : (fun _ : α => cvNatInv (Fintype.card α)) = ⇑(PMF.uniformFintype α) := by
      funext x
      rw [PMF.uniformFintype_apply, cvNatInv_eq_inv Fintype.card_ne_zero]
    rw [h]
    exact (PMF.uniformFintype α).2⟩

/-- The point mass of a signature: `PMF.pure a`, with the code of `cvPureCode`. -/
@[reducible]
noncomputable def cvPure {α : Type u} [DecidableEq α] (a : α) : PMF α :=
  PMF.pure a

/-- The uniform distribution of a signature: `PMF.uniformFintype α`, with the code of
`cvUniformCode`. -/
@[reducible]
noncomputable def cvUniform (α : Type u) [Fintype α] [Nonempty α] : PMF α :=
  PMF.uniformFintype α

/-- The compiler equation of `cvPure`. -/
@[csimp]
theorem cvPure_eq_cvPureCode : @cvPure.{u} = @cvPureCode.{u} := by
  funext α _ a
  ext x
  change PMF.pure a x = if x = a then 1 else 0
  rw [PMF.pure_apply]
  split_ifs <;> rfl

/-- The compiler equation of `cvUniform`. -/
@[csimp]
theorem cvUniform_eq_cvUniformCode : @cvUniform.{u} = @cvUniformCode.{u} := by
  funext α _ _
  ext x
  change PMF.uniformFintype α x = cvNatInv (Fintype.card α)
  rw [PMF.uniformFintype_apply, cvNatInv_eq_inv Fintype.card_ne_zero]

end CatCrypt.GameLang
