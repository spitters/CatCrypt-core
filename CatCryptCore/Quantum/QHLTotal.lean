/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.EffectAlgebra
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# Total and Partial Correctness Triples of Quantum Hoare Logic

The correctness triples of Ying (2011) for quantum instruments `C : QComp d α`
with a pre-effect `P` and outcome-indexed post-effects `Q : α → Effect d`.

* Total correctness `qTotal P C Q`: for every positive semidefinite `ρ`,
  `tr(P ρ) ≤ ∑ₐ tr(Qₐ Cₐ(ρ))`.
* Partial correctness `qPartial P C Q`: for every positive semidefinite `ρ`,
  `tr(P ρ) ≤ ∑ₐ tr(Qₐ Cₐ(ρ)) + (tr ρ - ∑ₐ tr Cₐ(ρ))`; the trace defect of the
  instrument (failure or abort) counts as success.

Because the adequacy of the effect-valued weakest precondition is an equality
(`EffectWP.wpQComp_adequacy`, `EffectWP.wpQCompPartial_adequacy`), each triple
is equivalent to a Löwner inequality `P ⪯ wp(C, Q)` against the corresponding
transformer, and every rule below is derived from a law of that transformer.

## Main definitions

* `qTotal`, `qPartial` — the total- and partial-correctness triples.

## Main results

* `qTotal_iff_le_wpQComp`, `qPartial_iff_le_wpQCompPartial` — each triple is
  the Löwner inequality `P ⪯ wpQComp C Q`, respectively
  `P ⪯ wpQCompPartial C Q`.
* Laws of the partial transformer: `wpQCompPartial_mono`, `wpQCompPartial_qpure`, `wpQCompPartial_qfail`,
  `wpQCompPartial_qbind`, `wpQCompPartial_localOp₁`.
* Rules for both triples: return (`qTotal_qpure`, `qPartial_qpure`), fail
  (`qTotal_qfail`, `qPartial_qfail`), bind with an outcome-dependent
  intermediate assertion (`qTotal_qbind`, `qPartial_qbind`), unitary
  (`qTotal_unitary`, `qPartial_unitary`), measurement (`qTotal_meas`,
  `qPartial_meas`), consequence (`qTotal_conseq`, `qPartial_conseq`), frame
  with an identity spectator (`qTotal_frame`, `qPartial_frame`).
* `qPartial_of_qTotal` — total correctness entails partial correctness.

## References

* Ying, M. — *Floyd–Hoare Logic for Quantum Programs*, ACM TOPLAS 33(6), 2011.
* D'Hondt, E. & Panangaden, P. — *Quantum weakest preconditions*, MSCS 16(3),
  2006.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.QHLTotal

open QHL (Effect)
open EffectWP
open EffectAlgebra (wpQComp_mono)

variable {d : ℕ} {α β : Type}

/-! ## The Löwner order tested on states -/

/-- The Löwner order of effects is the pointwise order of their trace pairings
    against positive semidefinite matrices. -/
theorem effect_le_iff_trace_re {E F : Effect d} :
    E ≤ F ↔ ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
      (E.val * ρ).trace.re ≤ (F.val * ρ).trace.re := by
  constructor
  · intro h ρ hρ
    have h' : (F.val - E.val).PosSemidef := h
    have h0 := trace_psd_mul_psd_nonneg _ ρ h' hρ
    rw [sub_mul, trace_sub, Complex.nonneg_iff] at h0
    simp only [Complex.sub_re] at h0
    linarith [h0.1]
  · intro h
    show (F.val - E.val).PosSemidef
    refine posSemidef_of_trace_mul_psd_nonneg
      (F.psd.isHermitian.sub E.psd.isHermitian) fun B hB => ?_
    rw [sub_mul, trace_sub]
    have hE := trace_psd_mul_psd_nonneg _ _ E.psd hB
    have hF := trace_psd_mul_psd_nonneg _ _ F.psd hB
    rw [Complex.nonneg_iff] at hE hF ⊢
    exact ⟨by simp only [Complex.sub_re]; linarith [h B hB],
      by simp only [Complex.sub_im]; linarith [hE.2, hF.2]⟩

/-! ## The triples -/

/-- **Total-correctness triple** `{P} C {Q}` of Ying (2011): on every positive
    semidefinite input `ρ`, the expected acceptance of the outcome-indexed
    postcondition is at least the acceptance of the precondition,
    `tr(P ρ) ≤ ∑ₐ tr(Qₐ Cₐ(ρ))`. -/
def qTotal (P : Effect d) (C : QComp d α) (Q : α → Effect d) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
    (P.val * ρ).trace.re ≤ (∑' a, ((Q a).val * C.branch a ρ).trace).re

/-- **Partial-correctness triple** `{P} C {Q}` of Ying (2011): the trace
    defect `tr ρ - ∑ₐ tr Cₐ(ρ)` of the instrument counts as success,
    `tr(P ρ) ≤ ∑ₐ tr(Qₐ Cₐ(ρ)) + (tr ρ - ∑ₐ tr Cₐ(ρ))`. -/
def qPartial (P : Effect d) (C : QComp d α) (Q : α → Effect d) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
    (P.val * ρ).trace.re ≤ (∑' a, ((Q a).val * C.branch a ρ).trace).re
      + (ρ.trace.re - (∑' a, (C.branch a ρ).trace).re)

section Finite

variable [Fintype α]

/-- The total-correctness triple is the Löwner inequality `P ⪯ wp(C, Q)`. -/
theorem qTotal_iff_le_wpQComp {P : Effect d} {C : QComp d α} {Q : α → Effect d} :
    qTotal P C Q ↔ P ≤ wpQComp C Q := by
  rw [effect_le_iff_trace_re]
  refine forall₂_congr fun ρ _ => ?_
  rw [wpQComp_adequacy, tsum_fintype]

/-- The partial-correctness triple is the Löwner inequality
    `P ⪯ wp_p(C, Q)` against the partial-correctness transformer. -/
theorem qPartial_iff_le_wpQCompPartial {P : Effect d} {C : QComp d α}
    {Q : α → Effect d} :
    qPartial P C Q ↔ P ≤ wpQCompPartial C Q := by
  rw [effect_le_iff_trace_re]
  refine forall₂_congr fun ρ _ => ?_
  rw [wpQCompPartial_adequacy, tsum_fintype, tsum_fintype, Complex.add_re,
    Complex.sub_re, add_comm]

/-- Total correctness entails partial correctness. -/
theorem qPartial_of_qTotal {P : Effect d} {C : QComp d α} {Q : α → Effect d}
    (h : qTotal P C Q) : qPartial P C Q :=
  qPartial_iff_le_wpQCompPartial.mpr
    (le_trans (qTotal_iff_le_wpQComp.mp h) (wpQComp_le_wpQCompPartial C Q))

/-! ## Laws of the transformers -/

/-- The partial-correctness transformer is the total one plus the trace
    defect `I - wp(C, I)`. -/
theorem wpQCompPartial_val (C : QComp d α) (Q : α → Effect d) :
    (wpQCompPartial C Q).val
      = 1 - (wpQComp C fun _ => Effect.one).val + (wpQComp C Q).val := rfl

/-- Monotonicity of the partial-correctness transformer in the postcondition. -/
theorem wpQCompPartial_mono (C : QComp d α) {Q Q' : α → Effect d}
    (h : ∀ a, Q a ≤ Q' a) : wpQCompPartial C Q ≤ wpQCompPartial C Q' := by
  have hW : ((wpQComp C Q').val - (wpQComp C Q).val).PosSemidef :=
    wpQComp_mono C h
  show ((wpQCompPartial C Q').val - (wpQCompPartial C Q).val).PosSemidef
  rw [wpQCompPartial_val, wpQCompPartial_val]
  convert hW using 1
  abel

/-- `wp_p` of `qpure a₀` is `Q a₀`. -/
theorem wpQCompPartial_qpure (a₀ : α) (Q : α → Effect d) :
    wpQCompPartial (QComp.qpure a₀ : QComp d α) Q = Q a₀ := by
  apply Effect.ext'
  rw [wpQCompPartial_val, wpQComp_qpure, wpQComp_qpure]
  simp [Effect.one]

/-- `wp_p` of the failing instrument is the identity effect. -/
theorem wpQCompPartial_qfail (Q : α → Effect d) :
    wpQCompPartial (QComp.qfail : QComp d α) Q = Effect.one := by
  apply Effect.ext'
  rw [wpQCompPartial_val, wpQComp_qfail, wpQComp_qfail]
  simp [Effect.zero, Effect.one]

/-- `wp_p` of a sequential composition is the composition of the `wp_p`
    transformers. -/
theorem wpQCompPartial_qbind [Fintype β] (C : QComp d α) (f : α → QComp d β)
    (Q : β → Effect d) :
    wpQCompPartial (QComp.qbind C f) Q
      = wpQCompPartial C (fun a => wpQCompPartial (f a) Q) := by
  apply Effect.ext'
  rw [wpQCompPartial_val, wpQCompPartial_val, wpQComp_qbind, wpQComp_qbind]
  simp only [wpQComp_val, wpQCompPartial_val, Effect.one, map_add, map_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end Finite

/-! ## Identity spectator -/

section Spectator

variable {d₁ d₂ : ℕ} [Fintype α]

/-- **Frame law** of `wp_p`: `wp_p(C ⊗ id, Q ⊗ I) = wp_p(C, Q) ⊗ I`. -/
@[deprecated "wpQCompPartial_localOp₁_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem wpQCompPartial_localOp₁ (C : QComp d₁ α) (hC : ∀ a, IsCPMap (C.branch a))
    (Q : α → Effect d₁) :
    wpQCompPartial (TensorProduct.localOp₁ (d₂ := d₂) C hC) (fun a => (Q a).kronOne d₂)
      = (wpQCompPartial C Q).kronOne d₂ := by
  apply Effect.ext'
  have hone : (fun _ : α => (Effect.one : Effect (d₁ * d₂)))
      = fun _ => (Effect.one : Effect d₁).kronOne d₂ := by
    rw [Effect.one_kronOne]
  rw [wpQCompPartial_val, hone, wpQComp_localOp₁, wpQComp_localOp₁]
  simp only [Effect.kronOne]
  rw [wpQCompPartial_val, TensorProduct.kronecker_add_left, TensorProduct.kronecker_sub_left,
    TensorProduct.kronecker_one_one]

end Spectator

/-! ## Rules of the total-correctness triple -/

section TotalRules

variable [Fintype α]

/-- **Return**: `{Q a₀} return a₀ {Q}`. -/
theorem qTotal_qpure (Q : α → Effect d) (a₀ : α) :
    qTotal (Q a₀) (QComp.qpure a₀) Q :=
  qTotal_iff_le_wpQComp.mpr (by rw [wpQComp_qpure])

/-- **Fail**: `{0} fail {Q}`. -/
theorem qTotal_qfail (Q : α → Effect d) :
    qTotal Effect.zero (QComp.qfail : QComp d α) Q :=
  qTotal_iff_le_wpQComp.mpr (by rw [wpQComp_qfail])

/-- **Bind** with an outcome-dependent intermediate assertion: from
    `{P} C {R}` and `{R a} f a {Q}` for every outcome `a`, conclude
    `{P} C >>= f {Q}`. -/
theorem qTotal_qbind [Fintype β] {P : Effect d} {R : α → Effect d}
    {Q : β → Effect d} {C : QComp d α} {f : α → QComp d β}
    (h₁ : qTotal P C R) (h₂ : ∀ a, qTotal (R a) (f a) Q) :
    qTotal P (QComp.qbind C f) Q := by
  rw [qTotal_iff_le_wpQComp, wpQComp_qbind]
  exact le_trans (qTotal_iff_le_wpQComp.mp h₁)
    (wpQComp_mono C fun a => qTotal_iff_le_wpQComp.mp (h₂ a))

/-- **Consequence**: strengthen the precondition and weaken the
    postcondition. -/
theorem qTotal_conseq {P P' : Effect d} {Q Q' : α → Effect d} {C : QComp d α}
    (h : qTotal P C Q) (hP : P' ≤ P) (hQ : ∀ a, Q a ≤ Q' a) :
    qTotal P' C Q' :=
  qTotal_iff_le_wpQComp.mpr
    (le_trans hP (le_trans (qTotal_iff_le_wpQComp.mp h) (wpQComp_mono C hQ)))

/-- **Measurement**: `{∑ₐ Mₐ† Qₐ Mₐ} measure M {Q}`. -/
theorem qTotal_meas (M : Measurement.MeasurementOps d α) (Q : α → Effect d)
    (P : Effect d) (hP : P.val = ∑ a, (M.op a)ᴴ * (Q a).val * M.op a) :
    qTotal P (Measurement.measureOps M) Q :=
  qTotal_iff_le_wpQComp.mpr
    (le_of_eq (Effect.ext' (hP.trans (wpQComp_measureOps M Q).symm)))

/-- **Frame** with an identity spectator: from `{P} C {Q}` conclude
    `{P ⊗ I} C ⊗ id {Q ⊗ I}`. -/
@[deprecated "qTotal_frame_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qTotal_frame {d₁ d₂ : ℕ} {P : Effect d₁} {Q : α → Effect d₁}
    {C : QComp d₁ α} (hC : ∀ a, IsCPMap (C.branch a)) (h : qTotal P C Q) :
    qTotal (P.kronOne d₂) (TensorProduct.localOp₁ C hC)
      (fun a => (Q a).kronOne d₂) := by
  rw [qTotal_iff_le_wpQComp, wpQComp_localOp₁]
  exact Effect.kronOne_mono (qTotal_iff_le_wpQComp.mp h)

end TotalRules

/-- **Unitary**: `{U† Q U} U {Q}`. -/
theorem qTotal_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) (Q : Effect d)
    (P : Effect d)
    (hP : P.val = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q.val * (U : Matrix (Fin d) (Fin d) ℂ)) :
    qTotal P (UnitaryChannel.unitaryChannel U) (fun _ => Q) := by
  rw [qTotal_iff_le_wpQComp]
  refine le_of_eq (Effect.ext' ?_)
  rw [hP, wpQComp_unitaryChannel]

/-! ## Rules of the partial-correctness triple -/

section PartialRules

variable [Fintype α]

/-- **Return**: `{Q a₀} return a₀ {Q}`. -/
theorem qPartial_qpure (Q : α → Effect d) (a₀ : α) :
    qPartial (Q a₀) (QComp.qpure a₀) Q :=
  qPartial_of_qTotal (qTotal_qpure Q a₀)

/-- **Fail**: `{P} fail {Q}` for every precondition `P`. -/
theorem qPartial_qfail (P : Effect d) (Q : α → Effect d) :
    qPartial P (QComp.qfail : QComp d α) Q := by
  rw [qPartial_iff_le_wpQCompPartial, wpQCompPartial_qfail]
  exact le_top (a := P)

/-- **Bind** with an outcome-dependent intermediate assertion. -/
theorem qPartial_qbind [Fintype β] {P : Effect d} {R : α → Effect d}
    {Q : β → Effect d} {C : QComp d α} {f : α → QComp d β}
    (h₁ : qPartial P C R) (h₂ : ∀ a, qPartial (R a) (f a) Q) :
    qPartial P (QComp.qbind C f) Q := by
  rw [qPartial_iff_le_wpQCompPartial, wpQCompPartial_qbind]
  exact le_trans (qPartial_iff_le_wpQCompPartial.mp h₁)
    (wpQCompPartial_mono C fun a => qPartial_iff_le_wpQCompPartial.mp (h₂ a))

/-- **Consequence**: strengthen the precondition and weaken the
    postcondition. -/
theorem qPartial_conseq {P P' : Effect d} {Q Q' : α → Effect d} {C : QComp d α}
    (h : qPartial P C Q) (hP : P' ≤ P) (hQ : ∀ a, Q a ≤ Q' a) :
    qPartial P' C Q' :=
  qPartial_iff_le_wpQCompPartial.mpr
    (le_trans hP (le_trans (qPartial_iff_le_wpQCompPartial.mp h)
      (wpQCompPartial_mono C hQ)))

/-- **Measurement**: `{∑ₐ Mₐ† Qₐ Mₐ} measure M {Q}`. -/
theorem qPartial_meas (M : Measurement.MeasurementOps d α) (Q : α → Effect d)
    (P : Effect d) (hP : P.val = ∑ a, (M.op a)ᴴ * (Q a).val * M.op a) :
    qPartial P (Measurement.measureOps M) Q :=
  qPartial_of_qTotal (qTotal_meas M Q P hP)

/-- **Frame** with an identity spectator: from `{P} C {Q}` conclude
    `{P ⊗ I} C ⊗ id {Q ⊗ I}`. -/
@[deprecated "qPartial_frame_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qPartial_frame {d₁ d₂ : ℕ} {P : Effect d₁} {Q : α → Effect d₁}
    {C : QComp d₁ α} (hC : ∀ a, IsCPMap (C.branch a)) (h : qPartial P C Q) :
    qPartial (P.kronOne d₂) (TensorProduct.localOp₁ C hC)
      (fun a => (Q a).kronOne d₂) := by
  rw [qPartial_iff_le_wpQCompPartial, wpQCompPartial_localOp₁]
  exact Effect.kronOne_mono (qPartial_iff_le_wpQCompPartial.mp h)

end PartialRules

/-- **Unitary**: `{U† Q U} U {Q}`. -/
theorem qPartial_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) (Q : Effect d)
    (P : Effect d)
    (hP : P.val = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q.val * (U : Matrix (Fin d) (Fin d) ℂ)) :
    qPartial P (UnitaryChannel.unitaryChannel U) (fun _ => Q) :=
  qPartial_of_qTotal (qTotal_unitary U Q P hP)

end CatCrypt.Quantum.QHLTotal
