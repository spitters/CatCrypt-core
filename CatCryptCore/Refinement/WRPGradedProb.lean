/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RRelWRPUC
public import CatCryptCore.Crypto.RC

/-!
# Squares of probabilistic programs up to an error

A square of grade `ε` between two families `G F : I → SPComp O` has the family `F` on top, the
family `G` at the bottom and identity vertical arrows; it states that `G x` refines `F x` up to
`ε` at equal heaps and equal results, for every input `x` (`RefinesFamilyUpTo G F ε`). Grades
are elements of the monoid `([0, ∞], +)`.

Squares of grade `ε` form a `([0, ∞], +)`-graded double category over the Kleisli category of
`SPComp`: identity squares have grade `0`, vertical pasting adds grades, horizontal pasting
(Kleisli composition) adds grades, and a square of grade `ε` is a square of every larger grade.
Horizontal pasting is `RefinesUpTo.bind`, with the continuation of the second square available
at equal intermediate results.

A square of grade `ε` is the bound `sdist G F ≤ ε` on the statistical distance, by completeness
of couplings for the statistical distance. Robust compilation of `F` by `π` up to `ε` is then
the square of grade `ε` with bottom `π` and top `F`, and the composition laws of robust
compilation are pasting laws of squares.

## Main results

* `refinesFamilyUpTo_refl`: identity squares have grade `0`.
* `RefinesFamilyUpTo.mono`: squares are monotone in the grade.
* `RefinesFamilyUpTo.vcomp`: vertical pasting adds grades.
* `RefinesFamilyUpTo.hcomp`: horizontal pasting, the Kleisli composite of the tops and of the
  bottoms, adds grades.
* `refinesFamilyUpTo_iff_sdist_le`: a square of grade `ε` is a statistical distance at most `ε`.
* `refinesFamilyUpTo_comm`: squares of grade `ε` are symmetric.
* `robustCompilation_iff_refinesFamilyUpTo`: robust compilation up to `ε` is a square of grade
  `ε`.
* `robustCompilation_vcomp`, `robustCompilation_hcomp`, `robustCompilation_mapSum_of_refines`:
  sequential, Kleisli and parallel composition of robust compilation from the pasting laws.

## Search words

graded double category, approximate refinement, robust compilation, statistical distance,
coupling, Kleisli composition, sequencing, horizontal composition, vertical composition,
parallel composition, coproduct tensor
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPGradedProb

open CatCrypt.Core CatCrypt.Prob CatCrypt.Relational CatCrypt.Crypto CatCrypt.Refinement.WRP
  RefinementWP
open scoped ENNReal

variable {I J O : Type} {ε ε₁ ε₂ : ℝ≥0∞}

/-! ## Squares and the statistical distance -/

/-- A bound on the statistical distance gives a square of the same grade, by completeness of
couplings for the statistical distance. -/
theorem refinesFamilyUpTo_of_sdist_le {G F : I → SPComp O} (h : sdist G F ≤ ε) :
    RefinesFamilyUpTo G F ε :=
  .of_rHoareApprox fun x => rHoareApprox_of_forall_absDiff fun D s =>
    sdist_le_of_forall h D x s

/-- **A square of grade `ε` is a statistical distance at most `ε`.** -/
theorem refinesFamilyUpTo_iff_sdist_le {G F : I → SPComp O} :
    RefinesFamilyUpTo G F ε ↔ sdist G F ≤ ε :=
  ⟨fun h => RefinesFamilyUpTo.sdist_le (h := h), refinesFamilyUpTo_of_sdist_le⟩

/-- Squares of grade `ε` are symmetric. -/
theorem refinesFamilyUpTo_comm {G F : I → SPComp O} :
    RefinesFamilyUpTo G F ε ↔ RefinesFamilyUpTo F G ε :=
  ⟨RefinesFamilyUpTo.symm, RefinesFamilyUpTo.symm⟩

/-! ## The graded double category -/

/-- Identity squares have grade `0`. -/
theorem refinesFamilyUpTo_refl (F : I → SPComp O) : RefinesFamilyUpTo F F 0 :=
  refinesFamilyUpTo_of_sdist_le (sdist_self F).le

/-- Squares are monotone in the grade. -/
theorem _root_.CatCrypt.Refinement.WRP.RefinesFamilyUpTo.mono {G F : I → SPComp O}
    (h : RefinesFamilyUpTo G F ε₁) (hε : ε₁ ≤ ε₂) : RefinesFamilyUpTo G F ε₂ :=
  refinesFamilyUpTo_of_sdist_le ((RefinesFamilyUpTo.sdist_le (h := h)).trans hε)

/-- **Vertical pasting adds grades**: a square with top `F` and bottom `G` above a square with
top `G` and bottom `H` gives a square with top `F` and bottom `H`. -/
theorem _root_.CatCrypt.Refinement.WRP.RefinesFamilyUpTo.vcomp {H G F : I → SPComp O}
    (h₁ : RefinesFamilyUpTo G F ε₁) (h₂ : RefinesFamilyUpTo H G ε₂) :
    RefinesFamilyUpTo H F (ε₁ + ε₂) :=
  refinesFamilyUpTo_of_sdist_le <| (sdist_triangle H G F).trans <|
    (add_le_add (RefinesFamilyUpTo.sdist_le (h := h₂))
      (RefinesFamilyUpTo.sdist_le (h := h₁))).trans_eq (add_comm _ _)

/-- **Horizontal pasting adds grades**: the Kleisli composite of the bottoms refines the Kleisli
composite of the tops, by `RefinesUpTo.bind`. -/
theorem _root_.CatCrypt.Refinement.WRP.RefinesFamilyUpTo.hcomp
    {G₁ F₁ : I → SPComp J} {G₂ F₂ : J → SPComp O}
    (h₁ : RefinesFamilyUpTo G₁ F₁ ε₁) (h₂ : RefinesFamilyUpTo G₂ F₂ ε₂) :
    RefinesFamilyUpTo (fun x => G₁ x >>= G₂) (fun x => F₁ x >>= F₂) (ε₁ + ε₂) :=
  ⟨fun x => RefinesUpTo.bind (h₁.refines x) fun y z =>
    refinesUpTo_indRel_of_rHoareApprox fun hyz => by
      subst hyz
      exact refinesUpTo_iff_rHoareApprox.1 (h₂.refines y)⟩

/-! ## Robust compilation -/

/-- **Robust compilation up to `ε` is a square of grade `ε`** with bottom the compiled family `π`
and top the source family `F`. -/
theorem robustCompilation_iff_refinesFamilyUpTo {π F : I → SPComp O} :
    RobustCompilation ε π F ↔ RefinesFamilyUpTo π F ε :=
  (RC_iff_sdist π F ε).trans refinesFamilyUpTo_iff_sdist_le.symm

/-- Sequential composition of robust compilation, vertical pasting of squares. -/
theorem robustCompilation_vcomp {π₁ π₂ π₃ : I → SPComp O}
    (h₁ : RobustCompilation ε₁ π₁ π₂) (h₂ : RobustCompilation ε₂ π₂ π₃) :
    RobustCompilation (ε₁ + ε₂) π₁ π₃ := by
  rw [robustCompilation_iff_refinesFamilyUpTo] at h₁ h₂ ⊢
  rw [add_comm]
  exact h₂.vcomp h₁

/-- Kleisli composition of robust compilation, horizontal pasting of squares. -/
theorem robustCompilation_hcomp {π₁ F₁ : I → SPComp J} {π₂ F₂ : J → SPComp O}
    (h₁ : RobustCompilation ε₁ π₁ F₁) (h₂ : RobustCompilation ε₂ π₂ F₂) :
    RobustCompilation (ε₁ + ε₂) (fun x => π₁ x >>= π₂) (fun x => F₁ x >>= F₂) := by
  rw [robustCompilation_iff_refinesFamilyUpTo] at h₁ h₂ ⊢
  exact h₁.hcomp h₂

/-- The coproduct tensor of squares, at the larger grade: each input runs one of the two
families, so the coproduct tensor is a horizontal pasting with an identity square on each
summand. -/
theorem _root_.CatCrypt.Refinement.WRP.RefinesFamilyUpTo.mapSum
    {I₁ O₁ I₂ O₂ : Type} {π₁ F₁ : I₁ → SPComp O₁}
    {π₂ F₂ : I₂ → SPComp O₂} (h₁ : RefinesFamilyUpTo π₁ F₁ ε₁)
    (h₂ : RefinesFamilyUpTo π₂ F₂ ε₂) :
    RefinesFamilyUpTo (mapSum π₁ π₂) (mapSum F₁ F₂) (ε₁ ⊔ ε₂) := by
  have hl := (h₁.hcomp (refinesFamilyUpTo_refl fun b => SPComp.pure (Sum.inl (β := O₂) b))).mono
    (ε₂ := ε₁ ⊔ ε₂) (by simp)
  have hr := (h₂.hcomp (refinesFamilyUpTo_refl fun b => SPComp.pure (Sum.inr (α := O₁) b))).mono
    (ε₂ := ε₁ ⊔ ε₂) (by simp)
  refine ⟨fun x => ?_⟩
  cases x with
  | inl a => exact hl.refines a
  | inr c => exact hr.refines c

/-- Parallel composition of robust compilation through the coproduct tensor of squares. -/
theorem robustCompilation_mapSum_of_refines {I₁ O₁ I₂ O₂ : Type} {π₁ F₁ : I₁ → SPComp O₁}
    {π₂ F₂ : I₂ → SPComp O₂} (h₁ : RobustCompilation ε₁ π₁ F₁)
    (h₂ : RobustCompilation ε₂ π₂ F₂) :
    RobustCompilation (ε₁ ⊔ ε₂) (mapSum π₁ π₂) (mapSum F₁ F₂) := by
  rw [robustCompilation_iff_refinesFamilyUpTo] at h₁ h₂ ⊢
  exact h₁.mapSum h₂

end CatCrypt.Refinement.WRPGradedProb
