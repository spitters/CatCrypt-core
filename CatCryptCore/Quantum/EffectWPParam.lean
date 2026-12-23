/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.EffectWP
public import QuantumFoundations.SubInstrument
public import QuantumFoundations.MatrixMap.Dual
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# Typed Weakest Preconditions for Subinstruments

The Heisenberg-picture weakest precondition of a subinstrument `p : SubInstrument A B α` with
input register `A`, output register `B` and finitely many outcomes. A postcondition assigns to
each outcome an effect on `B`; the precondition is the effect on `A` that gives every input state
the probability that the postcondition accepts the outcome and the output state:

```
tr(wp p Q * ρ) = ∑ a, tr(Q a * p.branch a ρ)
```

`EffectWP.wpQComp` is the case `A = B = Fin d`; it is stated for `Effect d`, whose matrices are
indexed by `Fin d`. Registers of a subinstrument are arbitrary finite types, so the effects here
form a separate carrier `Eff B`, with `Eff.ofEffect` embedding `Effect d` into `Eff (Fin d)`.

## Main definitions

* `Eff B`: positive semidefinite matrices `E` on `B` with `1 - E` positive semidefinite.
* `Eff.pad R E`: the effect `E ⊗ 1` on `B × R`, an identity spectator register `R`.
* `wp p Q`: the effect `∑ a, (p.branch a)†(Q a)` on `A`, with the trace dual
  `MatrixMap.dual` of each branch.

## Main results

* `wp_adequacy`: the defining trace duality.
* `wp_pure`, `wp_bind`, `wp_fail`: the monad laws for sequencing `A → B → C`.
* `wp_mono`: monotonicity in the postcondition.
* `wp_frame`: `wp (p.frame R) (· ⊗ 1) = wp p · ⊗ 1`.
* `wp_ofEffect_eq_wpQComp`: for `C : QComp d α` with the branches of `p`, `wp p` has the matrix of
  `EffectWP.wpQComp C`.

## References

* D'Hondt, E. & Panangaden, P. — *Quantum weakest preconditions*, Mathematical Structures in
  Computer Science 16(3), pp. 429–451, 2006.
-/

open scoped Matrix ComplexOrder Kronecker
open Matrix
open _root_.Quantum (SubInstrument MatrixMap DSubInstrument)

noncomputable section

namespace CatCrypt.Quantum.EffectWPParam

/-! ## Effects on a register -/

/-- An effect on the register `B`: a positive semidefinite matrix bounded above by the identity. -/
structure Eff (B : Type*) [Fintype B] [DecidableEq B] where
  /-- The underlying matrix. -/
  val : Matrix B B ℂ
  /-- The matrix is positive semidefinite. -/
  psd : val.PosSemidef
  /-- The identity bounds the matrix from above. -/
  le_one : (1 - val).PosSemidef

namespace Eff

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Effects are determined by their matrices. -/
theorem ext' {E F : Eff B} (h : E.val = F.val) : E = F := by
  cases E; cases F; cases h; rfl

/-- The Löwner order on effects. -/
instance : LE (Eff B) := ⟨fun E F => (F.val - E.val).PosSemidef⟩

/-- Unfolding lemma of the order on effects. -/
theorem le_def {E F : Eff B} : E ≤ F ↔ (F.val - E.val).PosSemidef := Iff.rfl

/-- The zero effect. -/
def zero : Eff B where
  val := 0
  psd := Matrix.PosSemidef.zero
  le_one := by simpa using Matrix.PosSemidef.one

/-- An effect of `QHL` as an effect on `Fin d`. -/
def ofEffect {d : ℕ} (E : QHL.Effect d) : Eff (Fin d) where
  val := E.val
  psd := E.psd
  le_one := E.le_one

/-- The effect `E ⊗ 1` on `B × R`, with an identity spectator register `R`. -/
def pad (R : Type*) [Fintype R] [DecidableEq R] (E : Eff B) : Eff (B × R) where
  val := E.val ⊗ₖ (1 : Matrix R R ℂ)
  psd := E.psd.kronecker Matrix.PosSemidef.one
  le_one := by
    have h : (1 : Matrix (B × R) (B × R) ℂ) - E.val ⊗ₖ (1 : Matrix R R ℂ) =
        (1 - E.val) ⊗ₖ (1 : Matrix R R ℂ) := by
      ext ⟨b, r⟩ ⟨b', r'⟩
      by_cases hb : b = b' <;> by_cases hr : r = r' <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb, hr, sub_mul]
    rw [h]
    exact E.le_one.kronecker Matrix.PosSemidef.one

end Eff

/-! ## The weakest precondition -/

section WP

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] {α β : Type*} [Fintype α] [Fintype β]

/-- Joint sub-unitality of the duals of the branches of a subinstrument. -/
theorem one_sub_sum_dual_one (p : SubInstrument A B α) :
    (1 - ∑ a, MatrixMap.dual (p.branch a) 1).PosSemidef := by
  have h := (p.isCP_total.isTNI_iff_dual_one).mp p.isTNI_total
  rwa [DSubInstrument.total_eq_sum_univ, MatrixMap.dual_sum, LinearMap.sum_apply] at h

/-- The weakest precondition of a subinstrument at an outcome-indexed postcondition:
`wp p Q = ∑ a, (p.branch a)†(Q a)`. -/
def wp (p : SubInstrument A B α) (Q : α → Eff B) : Eff A where
  val := ∑ a, MatrixMap.dual (p.branch a) (Q a).val
  psd := posSemidef_sum _ fun a _ => (p.isCP_branch a).dual.posSemidef (Q a).psd
  le_one := by
    have hdecomp : (1 : Matrix A A ℂ) - ∑ a, MatrixMap.dual (p.branch a) (Q a).val
        = (1 - ∑ a, MatrixMap.dual (p.branch a) 1)
          + ∑ a, MatrixMap.dual (p.branch a) (1 - (Q a).val) := by
      simp_rw [map_sub]
      rw [Finset.sum_sub_distrib]
      abel
    rw [hdecomp]
    exact (one_sub_sum_dual_one p).add
      (posSemidef_sum _ fun a _ => (p.isCP_branch a).dual.posSemidef (Q a).le_one)

/-- Unfolding lemma of `wp`. -/
theorem wp_val (p : SubInstrument A B α) (Q : α → Eff B) :
    (wp p Q).val = ∑ a, MatrixMap.dual (p.branch a) (Q a).val := rfl

/-- **Adequacy**: `tr(wp p Q * ρ) = ∑ a, tr(Q a * p.branch a ρ)`. -/
theorem wp_adequacy (p : SubInstrument A B α) (Q : α → Eff B) (ρ : Matrix A A ℂ) :
    ((wp p Q).val * ρ).trace = ∑ a, ((Q a).val * p.branch a ρ).trace := by
  simp [wp_val, Finset.sum_mul, trace_sum, MatrixMap.trace_dual_mul]

/-- **`wp_pure`**: the weakest precondition of `pure a₀` is `Q a₀`. -/
theorem wp_pure (a₀ : α) (Q : α → Eff A) :
    wp (SubInstrument.pure a₀ : SubInstrument A A α) Q = Q a₀ := by
  apply Eff.ext'
  rw [wp_val, Finset.sum_eq_single a₀]
  · rw [SubInstrument.branch_pure_self, MatrixMap.dual_id]
    simp
  · intro a _ h
    rw [SubInstrument.branch_pure_of_ne h, MatrixMap.dual_zero]
    simp
  · intro h
    exact absurd (Finset.mem_univ a₀) h

/-- **`wp_bind`**: sequencing `A → B → C` composes the weakest preconditions. -/
theorem wp_bind (p : SubInstrument A B α) (f : α → SubInstrument B C β) (Q : β → Eff C) :
    wp (p.bind f) Q = wp p (fun a => wp (f a) Q) := by
  apply Eff.ext'
  simp only [wp_val, DSubInstrument.branch_bind_apply_univ, MatrixMap.dual_sum,
    MatrixMap.dual_comp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact Finset.sum_comm

/-- The failing subinstrument has the zero weakest precondition. -/
theorem wp_fail (Q : α → Eff B) :
    wp (SubInstrument.fail : SubInstrument A B α) Q = Eff.zero := by
  apply Eff.ext'
  simp [wp_val, DSubInstrument.branch_fail, MatrixMap.dual_zero, Eff.zero]

/-- `wp` is monotone in the postcondition. -/
theorem wp_mono (p : SubInstrument A B α) {Q Q' : α → Eff B} (h : ∀ a, Q a ≤ Q' a) :
    wp p Q ≤ wp p Q' := by
  show ((wp p Q').val - (wp p Q).val).PosSemidef
  have h2 : (wp p Q').val - (wp p Q).val =
      ∑ a, MatrixMap.dual (p.branch a) ((Q' a).val - (Q a).val) := by
    simp [wp_val, map_sub, Finset.sum_sub_distrib]
  rw [h2]
  exact posSemidef_sum _ fun a _ => (p.isCP_branch a).dual.posSemidef (Eff.le_def.mp (h a))

end WP

/-! ## Frame -/

section Frame

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {α : Type*} [Fintype α] (R : Type*) [Fintype R] [DecidableEq R]

theorem trace_kronecker_mul (Y : Matrix B B ℂ) (F : Matrix R R ℂ)
    (M : Matrix (B × R) (B × R) ℂ) :
    ((Y ⊗ₖ F) * M).trace = ∑ r, ∑ r', F r r' * (Y * M.submatrix (·, r') (·, r)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- The trace pairing of `Y ⊗ 1` with the amplification of `Φ` is the pairing of `Φ†(Y) ⊗ 1` with
the input. -/
theorem trace_kronecker_one_mul_amplify (Φ : MatrixMap A B) (Y : Matrix B B ℂ)
    (σ : Matrix (A × R) (A × R) ℂ) :
    ((Y ⊗ₖ (1 : Matrix R R ℂ)) * Φ.amplify R σ).trace
      = ((MatrixMap.dual Φ Y ⊗ₖ (1 : Matrix R R ℂ)) * σ).trace := by
  rw [trace_kronecker_mul, trace_kronecker_mul]
  simp only [MatrixMap.amplify_apply_submatrix, MatrixMap.trace_dual_mul]

/-- **Frame law**: `wp (p.frame R) (fun a => (Q a).pad R) = (wp p Q).pad R`. -/
theorem wp_frame (p : SubInstrument A B α) (Q : α → Eff B) :
    wp (p.frame R) (fun a => (Q a).pad R) = (wp p Q).pad R := by
  apply Eff.ext'
  refine Matrix.ext_iff_trace_mul_left.mpr fun σ => ?_
  rw [Matrix.trace_mul_comm σ (wp (p.frame R) (fun a => (Q a).pad R)).val,
    Matrix.trace_mul_comm σ ((wp p Q).pad R).val, wp_adequacy]
  have hsum : ((wp p Q).pad R).val = ∑ a, (MatrixMap.dual (p.branch a) (Q a).val) ⊗ₖ
      (1 : Matrix R R ℂ) := by
    ext ⟨b, r⟩ ⟨b', r'⟩
    simp [Eff.pad, wp_val, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hsum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Eff.pad]
  rw [DSubInstrument.branch_frame_apply, trace_kronecker_one_mul_amplify]

end Frame

/-! ## Agreement with `EffectWP.wpQComp` -/

section Agree

variable {d : ℕ} {α : Type} [Fintype α]

theorem dualMap_eq_dual (Φ : MatrixMap (Fin d) (Fin d)) (Y : Matrix (Fin d) (Fin d) ℂ) :
    dualMap Φ Y = MatrixMap.dual Φ Y := by
  refine Matrix.ext_iff_trace_mul_left.mpr (fun X => ?_)
  rw [Matrix.trace_mul_comm X (dualMap Φ Y), Matrix.trace_mul_comm X (MatrixMap.dual Φ Y),
    dual_spec, MatrixMap.trace_dual_mul]

/-- If the branches of `C : QComp d α` are those of `p`, then `wp p` has the matrix of
`EffectWP.wpQComp C`. -/
theorem wp_ofEffect_eq_wpQComp (p : SubInstrument (Fin d) (Fin d) α) (C : QComp d α)
    (hC : ∀ a, C.branch a = p.branch a) (Q : α → QHL.Effect d) :
    (wp p (fun a => Eff.ofEffect (Q a))).val = (EffectWP.wpQComp C Q).val := by
  rw [wp_val, EffectWP.wpQComp_val]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hC a, dualMap_eq_dual]
  rfl

end Agree

end CatCrypt.Quantum.EffectWPParam
