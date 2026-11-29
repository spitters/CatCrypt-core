/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPGradedLevel
public import CatCryptCore.Refinement.WRPGraded

/-!
# The graded level of quantum channels

Channels `QComp d Unit` on a single object with the squares `GSq ε a c` of `WRPGraded` form a
`[0, ∞]`-graded level with horizontal composition: the composite is sequencing and horizontal
pasting adds grades. Each law is a pasting law of `WRPGraded`. The squares are one-sided: at
grade `0` a square is Loewner dominance of the bottom over the top.

## Main definitions

* `channelLevel d`: the graded level of channels of dimension `d`, with `Sq ε a c` the square
  `GSq ε a c`.

## Search words

graded level, graded double category, approximate refinement, quantum channel, sequencing, error
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPGradedInstances

open CatCrypt.Quantum CatCrypt.Refinement.WRPGraded CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal

/-- The graded level of channels of dimension `d` on a single object: the square of grade `ε`
with top `a` and bottom `c` is `GSq ε a c`, the composite is sequencing, and horizontal pasting
adds grades. -/
noncomputable def channelLevel (d : ℕ) :
    GradedLevelH (fun _ _ : Unit => QComp d Unit) ℝ≥0∞ where
  Sq ε a c := GSq ε a c
  id a := GSq.id a
  mono h hε := GSq.mono h hε
  vcomp h₁ h₂ := GSq.vcomp h₁ h₂
  comp a b := a >>= fun _ => b
  hgrade ε₁ ε₂ := ε₁ + ε₂
  hcomp h₁ h₂ := GSq.hcomp h₁ h₂

end CatCrypt.Refinement.WRPGradedInstances
