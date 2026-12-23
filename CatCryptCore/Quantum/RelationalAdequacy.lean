/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.MixedCoupling
public import CatCryptCore.Crypto.UCMonad.QDistHub
public import Mathlib.Analysis.Matrix.Order

/-!
# Adequacy of the quantum relational judgments at quantum equality

Relational judgments at the symmetric-subspace precondition `symProj d`
(quantum equality) with marginal-forcing postconditions, read as statements
about the programs themselves.

* `qIndist_of_qRHoareApprox_symProj` — a grade-`ε` judgment gives
  `QRHL.qIndist C₁ C₂ (ofReal ε)` over every density input;
* `qdist_le_of_qRHoareApprox_symProj` — the Kleisli form: the quantum UC
  distance `UCMonad.QuantumUC.qdist f g` is at most `ofReal ε`;
* `eq_of_qRHoare_symProj` — an exact judgment forces `C₁ = C₂`.

The self-coupling of every positive semidefinite state at quantum equality
is `MixedCoupling.qCoupling_symProj_mixed`, and closure of couplings under
non-negative scaling is `QCoupling.smul_real`. The exact form uses that the
branches of the two programs are linear maps agreeing on positive
semidefinite matrices, which span all matrices (`CStarAlgebra.span_nonneg`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder MatrixOrder ENNReal

noncomputable section

namespace CatCrypt.Quantum.RelationalAdequacy

open CatCrypt.Quantum.RelationalWP
open CatCrypt.Quantum.ApproxRelational
open CatCrypt.Quantum.MixedCoupling
open CatCrypt.Crypto.UCMonad.QDistHub

variable {d : ℕ} {α β : Type}

/-- A grade-`ε` judgment at quantum equality with marginal-forcing
postconditions makes the two programs `ofReal ε`-indistinguishable. -/
theorem qIndist_of_qRHoareApprox_symProj [Fintype α] {Q : α → Proj (d * d)}
    {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a)) :
    QRHL.qIndist C₁ C₂ (ENNReal.ofReal ε) :=
  fun D ρ => qRHoareApprox_symProj_absDiff_prTrue_Q h hQ ρ D

/-- Kleisli form: grade-`ε` judgments at quantum equality at every input bound
the quantum UC distance of the two families by `ofReal ε`. -/
theorem qdist_le_of_qRHoareApprox_symProj [Fintype β] {f g : α → QComp d β}
    {Q : α → β → Proj (d * d)} {ε : ℝ}
    (h : ∀ a, qRHoareApprox ε (symProj d) (f a) (g a) (Q a))
    (hQ : ∀ a b, MarginalEq (Q a b)) :
    UCMonad.QuantumUC.qdist f g ≤ ENNReal.ofReal ε := by
  rw [qdist_eq_iSup_const]
  exact iSup_le fun a => (qIndist_iff_qdist_le _ _ _).mp
    (qIndist_of_qRHoareApprox_symProj (h a) (hQ a))

/-- An exact judgment at quantum equality with marginal-forcing
postconditions forces the two programs to be equal. -/
theorem eq_of_qRHoare_symProj {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α}
    (h : qRHoare (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a)) : C₁ = C₂ :=
  QComp.ext fun a => LinearMap.ext_on CStarAlgebra.span_nonneg fun _ hρ =>
    qRHoare_symProj_branch_eq h hQ (Matrix.nonneg_iff_posSemidef.mp hρ) a

end CatCrypt.Quantum.RelationalAdequacy
