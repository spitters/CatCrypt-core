/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RustMFail
public import CatCryptCore.Refinement.WRPGradedLevel
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Graded failure refinement: a failure probability under an input distribution

`FailRefOn P c f` excludes failure on `P` and allows it outside. When the inputs are drawn
from a distribution `D`, the mass of `¬ P` bounds the probability that `c` fails. This file
states that bound as a graded refinement in the sense of `WRPGradedLevel`.

The expectation transformer `wpE c Q` of a `RustM` computation is `Q v` at a value `v` and
`0` at a failure or at divergence. The square of grade `ε` under `D` with top `a` and bottom
`c` (`GFailRef D ε a c`) states that for every postcondition `Q` with values in `[0, 1]`, the
expectation of `wpE (a x) Q` over `x ∼ D` exceeds that of `wpE (c x) Q` by at most `ε`. At the
top `pure ∘ f`, a square of grade `ε` bounds the failure probability of `c` by `ε`
(`GFailRef.failMass_le`). Squares under a fixed input distribution form a `[0, ∞]`-graded level
(`failLevel`): identity squares have grade `0`, squares are monotone in the grade, and vertical
pasting adds grades. Horizontal pasting adds grades when the input distribution of the second
square is the image of the first under the pure function on top (`GFailRef.comp`).

## Main definitions

* `wpE c Q`: the expectation transformer of `RustM`.
* `failMass D c`: the probability under `D` that `c` fails or diverges.
* `GFailRef D ε a c`: `c` refines `a` up to the failure mass `ε` under `D`.
* `DistObj`, `failLevel`: types with an input distribution, and the graded level of `RustM`
  functions over them.

## Main results

* `gFailRef_of_failRefOn`: `FailRefOn P c f` and `Pr_D[¬ P] ≤ ε` give the square of grade
  `ε` with top `pure ∘ f` and bottom `c`.
* `GFailRef.failMass_le`: a square of grade `ε` with top `pure ∘ f` bounds `failMass D c` by
  `ε`.
* `failMass_le_of_failRefOn`: the composite of the two.
* `GFailRef.refl`, `GFailRef.mono`, `GFailRef.vcomp`, `GFailRef.comp`: the graded laws.

## Search words

failure probability, failure budget, graded refinement, panic probability, overflow
probability, input distribution, expectation transformer, RustM
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Refinement.RustMFail

open CatCrypt.Refinement.WRPGradedLevel

variable {α β γ : Type}

/-- The expectation transformer of `RustM`: `Q v` at a value `v`, `0` at a failure or at
divergence. -/
def wpE (c : RustM β) (Q : β → ℝ≥0∞) : ℝ≥0∞ :=
  match c with
  | .ok v => Q v
  | .fail _ => 0
  | .div => 0

@[simp] theorem wpE_ok (v : β) (Q : β → ℝ≥0∞) : wpE (.ok v) Q = Q v := rfl

@[simp] theorem wpE_pure (v : β) (Q : β → ℝ≥0∞) : wpE (pure v : RustM β) Q = Q v := rfl

/-- The expectation transformer of a sequence. -/
theorem wpE_bind (c : RustM α) (k : α → RustM β) (Q : β → ℝ≥0∞) :
    wpE (c >>= k) Q = wpE c (fun y => wpE (k y) Q) := by
  cases c <;> rfl

/-- A postcondition bounded by `1` has an expectation bounded by `1`. -/
theorem wpE_le_one (c : RustM β) {Q : β → ℝ≥0∞} (hQ : ∀ v, Q v ≤ 1) : wpE c Q ≤ 1 := by
  cases c with
  | ok v => exact hQ v
  | fail _ => exact zero_le_one
  | div => exact zero_le_one

/-- The probability under `D` that the computation `c x` fails or diverges. -/
noncomputable def failMass (D : PMF α) (c : α → RustM β) : ℝ≥0∞ :=
  ∑' x, D x * (1 - wpE (c x) (fun _ => 1))

/-- The square of grade `ε` under the input distribution `D`, with top `a` and bottom `c`: at
every postcondition with values in `[0, 1]`, the expectation of `a` exceeds that of `c` by at
most `ε`. -/
def GFailRef (D : PMF α) (ε : ℝ≥0∞) (a c : α → RustM β) : Prop :=
  ∀ Q : β → ℝ≥0∞, (∀ v, Q v ≤ 1) →
    ∑' x, D x * wpE (a x) Q ≤ ∑' x, D x * wpE (c x) Q + ε

/-! ## The graded laws -/

/-- Identity squares have grade `0`. -/
theorem GFailRef.refl (D : PMF α) (a : α → RustM β) : GFailRef D 0 a a :=
  fun _ _ => by rw [add_zero]

/-- Squares are monotone in the grade. -/
theorem GFailRef.mono {D : PMF α} {ε ε' : ℝ≥0∞} {a c : α → RustM β} (h : GFailRef D ε a c)
    (hε : ε ≤ ε') : GFailRef D ε' a c :=
  fun Q hQ => (h Q hQ).trans (add_le_add le_rfl hε)

/-- Vertical pasting adds grades. -/
theorem GFailRef.vcomp {D : PMF α} {ε₁ ε₂ : ℝ≥0∞} {a b c : α → RustM β}
    (h₁ : GFailRef D ε₁ a b) (h₂ : GFailRef D ε₂ b c) : GFailRef D (ε₁ + ε₂) a c := by
  intro Q hQ
  calc ∑' x, D x * wpE (a x) Q ≤ ∑' x, D x * wpE (b x) Q + ε₁ := h₁ Q hQ
    _ ≤ (∑' x, D x * wpE (c x) Q + ε₂) + ε₁ := add_le_add (h₂ Q hQ) le_rfl
    _ = ∑' x, D x * wpE (c x) Q + (ε₁ + ε₂) := by rw [add_assoc, add_comm ε₂]

/-- The expectation of `g` under the image `D.map f` is the expectation of `g ∘ f` under `D`. -/
theorem tsum_map_mul (D : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' y, (D.map f) y * g y = ∑' x, D x * g (f x) := by
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  simp_rw [ite_mul, zero_mul]
  classical
  convert tsum_ite_eq (f x) (fun a => D x * g a)

/-- **Horizontal pasting.** A square under `D` with top `pure ∘ f₁` and a square under the
image `D.map f₁` with top `pure ∘ f₂` paste to the square of the Kleisli composites, at the
sum of the grades. -/
theorem GFailRef.comp {D : PMF α} {ε₁ ε₂ : ℝ≥0∞} {f₁ : α → β} {f₂ : β → γ}
    {c₁ : α → RustM β} {c₂ : β → RustM γ}
    (h₁ : GFailRef D ε₁ (fun x => pure (f₁ x)) c₁)
    (h₂ : GFailRef (D.map f₁) ε₂ (fun y => pure (f₂ y)) c₂) :
    GFailRef D (ε₁ + ε₂) (fun x => pure (f₂ (f₁ x))) (fun x => c₁ x >>= c₂) := by
  intro Q hQ
  have h₂' := h₂ Q hQ
  simp only [wpE_pure] at h₂'
  rw [tsum_map_mul, tsum_map_mul] at h₂'
  have h₁' := h₁ (fun y => wpE (c₂ y) Q) (fun y => wpE_le_one _ hQ)
  simp only [wpE_pure] at h₁'
  simp only [wpE_pure, wpE_bind]
  calc ∑' x, D x * Q (f₂ (f₁ x)) ≤ ∑' x, D x * wpE (c₂ (f₁ x)) Q + ε₂ := h₂'
    _ ≤ (∑' x, D x * wpE (c₁ x) (fun y => wpE (c₂ y) Q) + ε₁) + ε₂ :=
        add_le_add h₁' le_rfl
    _ = _ := by rw [add_assoc]

/-! ## Failure probability -/

/-- **From the precondition to the grade.** If `c` refines `f` under `P`, and `¬ P` has mass
at most `ε` under `D`, the square of grade `ε` with top `pure ∘ f` and bottom `c` holds. -/
theorem gFailRef_of_failRefOn {D : PMF α} {ε : ℝ≥0∞} {P : α → Prop} {c : α → RustM β}
    {f : α → β} (h : FailRefOn P c f) (hε : D.toOuterMeasure {x | ¬ P x} ≤ ε) :
    GFailRef D ε (fun x => pure (f x)) c := by
  intro Q hQ
  rw [PMF.toOuterMeasure_apply] at hε
  have hpt : ∀ x, D x * wpE (pure (f x) : RustM β) Q ≤
      D x * wpE (c x) Q + Set.indicator {x | ¬ P x} D x := by
    intro x
    by_cases hx : P x
    · rw [h x hx]
      exact le_self_add
    · rw [Set.indicator_of_mem (by exact hx)]
      calc D x * wpE (pure (f x) : RustM β) Q ≤ D x * 1 := by
            gcongr; exact wpE_le_one _ hQ
        _ = D x := mul_one _
        _ ≤ _ := le_add_self
  calc ∑' x, D x * wpE (pure (f x) : RustM β) Q
      ≤ ∑' x, (D x * wpE (c x) Q + Set.indicator {x | ¬ P x} D x) :=
        tsum_le_tsum hpt
    _ = ∑' x, D x * wpE (c x) Q + ∑' x, Set.indicator {x | ¬ P x} D x := tsum_add
    _ ≤ ∑' x, D x * wpE (c x) Q + ε := add_le_add le_rfl hε

/-- **The grade bounds the failure probability.** A square of grade `ε` with top `pure ∘ f`
and bottom `c` bounds the probability under `D` that `c` fails by `ε`. -/
theorem GFailRef.failMass_le {D : PMF α} {ε : ℝ≥0∞} {c : α → RustM β} {f : α → β}
    (h : GFailRef D ε (fun x => pure (f x)) c) : failMass D c ≤ ε := by
  have h1 := h (fun _ => 1) (fun _ => le_rfl)
  simp only [wpE_pure, mul_one, PMF.tsum_coe] at h1
  have hle : ∀ x, wpE (c x) (fun _ => 1) ≤ 1 := fun x => wpE_le_one _ (fun _ => le_rfl)
  have hsplit : ∑' x, D x * (1 - wpE (c x) (fun _ => 1)) + ∑' x, D x * wpE (c x) (fun _ => 1)
      = 1 := by
    rw [← tsum_add]
    simp_rw [← mul_add, tsub_add_cancel_of_le (hle _), mul_one]
    exact PMF.tsum_coe D
  have hfin : ∑' x, D x * wpE (c x) (fun _ => 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' x, D x * wpE (c x) (fun _ => 1) ≤ ∑' x, D x * 1 :=
          tsum_le_tsum fun x => by gcongr; exact hle x
      _ = 1 := by simp_rw [mul_one]; exact PMF.tsum_coe D
  unfold failMass
  calc ∑' x, D x * (1 - wpE (c x) (fun _ => 1))
      = 1 - ∑' x, D x * wpE (c x) (fun _ => 1) := ENNReal.eq_sub_of_add_eq hfin hsplit
    _ ≤ ε := tsub_le_iff_left.2 h1

/-- **Failure probability of a refinement.** If `c` refines `f` under `P`, the probability
under `D` that `c` fails is at most the mass of `¬ P`. -/
theorem failMass_le_of_failRefOn {D : PMF α} {P : α → Prop} {c : α → RustM β} {f : α → β}
    (h : FailRefOn P c f) : failMass D c ≤ D.toOuterMeasure {x | ¬ P x} :=
  (gFailRef_of_failRefOn (ε := D.toOuterMeasure {x | ¬ P x}) h le_rfl).failMass_le

/-! ## The graded level -/

/-- A type of inputs with an input distribution. -/
structure DistObj where
  /-- The type of inputs. -/
  carrier : Type
  /-- The input distribution. -/
  dist : PMF carrier

/-- The `[0, ∞]`-graded level of `RustM` functions under input distributions: the square of
grade `ε` from `a` to `c` at the source `A` is `GFailRef A.dist ε a c`. -/
def failLevel : GradedLevel (fun A B : DistObj => A.carrier → RustM B.carrier) ℝ≥0∞ where
  Sq {A _} ε a c := GFailRef A.dist ε a c
  id a := GFailRef.refl _ a
  mono h hε := h.mono hε
  vcomp h₁ h₂ := h₁.vcomp h₂

end CatCrypt.Refinement.RustMFail
