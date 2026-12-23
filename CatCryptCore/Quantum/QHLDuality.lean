/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QHLTotal
public import CatCryptCore.Quantum.EffectModule

/-!
# Duality of the Quantum Hoare Triples

The upper-bound triple `QHL.qHoare P C Q` (`∑ₐ tr(Qₐ Cₐ ρ) ≤ tr(P ρ)`) and the
lower-bound triples `QHLTotal.qTotal` and `QHLTotal.qPartial` of Ying (2011)
are related by the Löwner order against the weakest precondition
`EffectWP.wpQComp` and by the orthosupplement `Eᗮ = I − E`
(`EffectModule.orthosupp`).

## Main results

* `qHoare_and_qTotal_iff` — on a finite outcome type, the upper-bound and the
  total-correctness triple hold together exactly when `P = wpQComp C Q`.
* `qPartial_iff_qHoare_orthosupp` — for every instrument, partial correctness
  of `{P} C {Q}` is the upper-bound triple at the orthosupplements,
  `{Pᗮ} C {a ↦ (Q a)ᗮ}`.
* `qTotal_iff_qPartial_of_tp` — for a trace-preserving instrument total and
  partial correctness coincide.

The Löwner form of the upper-bound triple, `qHoare P C Q ↔ wpQComp C Q ≤ P`,
is `EffectWP.qHoare_iff_wpQComp_le`.

## References

* Ying, M. — *Floyd–Hoare Logic for Quantum Programs*, ACM TOPLAS 33(6), 2011.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.QHLDuality

open QHL (Effect qHoare)
open QHLTotal (qTotal qPartial qTotal_iff_le_wpQComp)
open EffectWP (wpQComp qHoare_iff_wpQComp_le)
open EffectModule (orthosupp orthosupp_val)

variable {d : ℕ} {α : Type}

/-- The pairings `tr(Qₐ Cₐ(ρ))` of an instrument at a positive semidefinite
    input are summable: they are nonnegative reals bounded by the summable
    traces `tr Cₐ(ρ)`. -/
theorem summable_trace_pair_of_psd (C : QComp d α) (Q : α → Effect d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    Summable fun a => ((Q a).val * C.branch a ρ).trace := by
  have hnn : ∀ a, 0 ≤ ((Q a).val * C.branch a ρ).trace := fun a =>
    trace_psd_mul_psd_nonneg _ _ (Q a).psd (C.branch_psd a ρ hρ)
  have hle : ∀ a, ((Q a).val * C.branch a ρ).trace.re ≤ (C.branch a ρ).trace.re := by
    intro a
    have h := trace_psd_mul_psd_nonneg _ _ (Q a).le_one (C.branch_psd a ρ hρ)
    rw [sub_mul, one_mul, trace_sub, Complex.nonneg_iff] at h
    simp only [Complex.sub_re] at h
    linarith [h.1]
  have hre : Summable fun a => ((Q a).val * C.branch a ρ).trace.re :=
    (trace_re_summable (C.branch_summable ρ)).of_nonneg_of_le
      (fun a => (Complex.nonneg_iff.mp (hnn a)).1) hle
  refine (Complex.summable_ofReal.mpr hre).congr fun a => ?_
  exact Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp (hnn a)).2])

/-- On a finite outcome type, the upper-bound triple and the total-correctness
    triple hold together exactly when `P` is the weakest precondition. -/
theorem qHoare_and_qTotal_iff [Fintype α] {P : Effect d} {C : QComp d α}
    {Q : α → Effect d} :
    qHoare P C Q ∧ qTotal P C Q ↔ P = wpQComp C Q := by
  rw [qHoare_iff_wpQComp_le, qTotal_iff_le_wpQComp, le_antisymm_iff, and_comm]

/-- Partial correctness of `{P} C {Q}` is the upper-bound triple at the
    orthosupplements `{Pᗮ} C {a ↦ (Q a)ᗮ}`, for every instrument. -/
theorem qPartial_iff_qHoare_orthosupp {P : Effect d} {C : QComp d α}
    {Q : α → Effect d} :
    qPartial P C Q ↔ qHoare (orthosupp P) C fun a => orthosupp (Q a) := by
  refine forall₂_congr fun ρ hρ => ?_
  have key : (∑' a, ((orthosupp (Q a)).val * C.branch a ρ).trace)
      = ∑' a, (C.branch a ρ).trace - ∑' a, ((Q a).val * C.branch a ρ).trace := by
    simp only [orthosupp_val, sub_mul, one_mul, trace_sub]
    exact (trace_summable (C.branch_summable ρ)).tsum_sub (summable_trace_pair_of_psd C Q hρ)
  rw [key, orthosupp_val, sub_mul, one_mul, trace_sub, Complex.sub_re, Complex.sub_re]
  constructor <;> intro h <;> linarith

/-- For a trace-preserving instrument the trace defect vanishes, so total and
    partial correctness coincide. -/
theorem qTotal_iff_qPartial_of_tp {P : Effect d} {C : QComp d α} {Q : α → Effect d}
    (htp : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
      (∑' a, (C.branch a ρ).trace).re = ρ.trace.re) :
    qTotal P C Q ↔ qPartial P C Q := by
  refine forall₂_congr fun ρ hρ => ?_
  rw [htp ρ hρ, sub_self, add_zero]

end CatCrypt.Quantum.QHLDuality
