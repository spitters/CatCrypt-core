/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPGradedLevel
public import CatCryptCore.Refinement.WRPGradedProb

/-!
# The graded level of probabilistic programs

Families `I → SPComp O` with the squares `RefinesFamilyUpTo bot top ε` of `WRPGradedProb` form a
`[0, ∞]`-graded level with horizontal composition: the composite is Kleisli composition and
horizontal pasting adds grades. Each law is a pasting law of `WRPGradedProb`.

## Main definitions

* `spcompLevel`: the graded level of `SPComp` families, with `Sq ε F G` the square
  `RefinesFamilyUpTo G F ε`.

## Search words

graded level, graded double category, approximate refinement, statistical distance, Kleisli
composition, SPComp
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPGradedInstances

open CatCrypt.Core CatCrypt.Refinement.WRP CatCrypt.Refinement.WRPGradedProb
  CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal

/-- The graded level of `SPComp` families: the square of grade `ε` with top `F` and bottom `G`
is `RefinesFamilyUpTo G F ε`, the composite is Kleisli composition, and horizontal pasting adds
grades. -/
noncomputable def spcompLevel : GradedLevelH (fun I O : Type => I → SPComp O) ℝ≥0∞ where
  Sq ε F G := RefinesFamilyUpTo G F ε
  id F := refinesFamilyUpTo_refl F
  mono h hε := RefinesFamilyUpTo.mono h hε
  vcomp h₁ h₂ := RefinesFamilyUpTo.vcomp h₁ h₂
  comp F₁ F₂ := fun x => F₁ x >>= F₂
  hgrade ε₁ ε₂ := ε₁ + ε₂
  hcomp h₁ h₂ := RefinesFamilyUpTo.hcomp h₁ h₂

end CatCrypt.Refinement.WRPGradedInstances
