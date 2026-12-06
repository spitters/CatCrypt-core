/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.KroneckerPSD
public import Mathlib.Analysis.Matrix.Order
public import CatCryptCore.Quantum.Measurement
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# Quantum Hoare Logic (qHL)

Defines a quantum Hoare logic for `QComp d α` programs, following Ying (2011).

## Mathematical Background

Quantum predicates are **effects**: PSD operators `E` with `0 ≤ E ≤ I`.
The judgment `{P} C {Q}` means: for all density matrices ρ,

```
∑_a tr(Q(a) · C.branch(a)(ρ)) ≤ tr(P · ρ)
```

Equivalently in the Heisenberg picture: `∑_a C†_a(Q(a)) ⊑ P` (Löwner order).

## Main Definitions

* `Effect d` — quantum predicate (PSD operator between 0 and I)
* `qHoare` — the qHL judgment
* Rules: `qhl_skip`, `qhl_seq`, `qhl_unitary`, `qhl_meas`, `qhl_conseq`, `qhl_frame`

## References

* Ying, M. — *Floyd–Hoare Logic for Quantum Programs*, ACM TOPLAS 33(6), 2011
* D'Hondt, E. & Panangaden, P. — *Quantum Weakest Preconditions*, MSCS 16(3), 2006
-/

open scoped Matrix ComplexOrder ENNReal Matrix.Norms.Elementwise
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.QHL

variable {d : ℕ} {α β : Type}

/-! ## Quantum Predicates (Effects) -/

/-- An **effect** on a d-dimensional system: a PSD operator with `0 ≤ E ≤ I`.
    Effects are quantum analogues of classical predicates (events). -/
structure Effect (d : ℕ) where
  /-- The underlying matrix. -/
  val : Matrix (Fin d) (Fin d) ℂ
  /-- Non-negativity: E ≥ 0. -/
  psd : val.PosSemidef
  /-- Bounded above by identity: I − E ≥ 0. -/
  le_one : (1 - val).PosSemidef

/-- The zero effect (always reject). -/
def Effect.zero : Effect d where
  val := 0
  psd := Matrix.PosSemidef.zero
  le_one := by simp only [sub_zero]; exact Matrix.PosSemidef.one

/-- The identity effect (always accept). -/
def Effect.one : Effect d where
  val := 1
  psd := Matrix.PosSemidef.one
  le_one := by simp; exact Matrix.PosSemidef.zero

/-- Löwner order on effects: `E₁ ⊑ E₂` iff `E₂ - E₁` is PSD. -/
def Effect.le (E₁ E₂ : Effect d) : Prop :=
  (E₂.val - E₁.val).PosSemidef

instance : LE (Effect d) where le := Effect.le

/-! ## The qHL Judgment -/

/-- **Quantum Hoare Logic judgment** `{P} C {Q}`.

    For a quantum program `C : QComp d α` with pre-effect `P : Effect d` and
    outcome-dependent post-effects `Q : α → Effect d`:

    `∀ ρ PSD, ∑'_a tr(Q(a).val * C.branch(a)(ρ)).re ≤ tr(P.val * ρ).re`

    This is the weakest-precondition formulation: `P` upper-bounds the expected
    post-measurement value of `Q`. -/
def qHoare (P : Effect d) (C : QComp d α) (Q : α → Effect d) : Prop :=
  ∀ (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.PosSemidef →
    (∑' a, ((Q a).val * C.branch a ρ).trace).re ≤ (P.val * ρ).trace.re

/-- Uniform qHL: post-effect independent of outcome. -/
def qHoareU (P : Effect d) (C : QComp d α) (Q : Effect d) : Prop :=
  qHoare P C (fun _ => Q)

notation "⟨" P "⟩ " C " ⟨" Q "⟩" => qHoare P C Q

/-! ## Structural Rules -/

/-- **Skip rule**: `{Q a₀} pure a₀ {Q}`.
    Applying the pure computation yields the identity channel on branch `a₀`. -/
theorem qhl_skip (Q : α → Effect d) (a₀ : α) :
    qHoare (Q a₀) (QComp.qpure a₀) Q := by
  intro ρ _
  -- pure a₀: branch a₀ = id, branch a' = 0 for a' ≠ a₀
  simp only [qHoare, QComp.qpure] at *
  -- Collapse the tsum: only branch a₀ contributes
  rw [tsum_eq_single a₀ (fun a ha => by simp [ha])]
  simp

/-- **Fail rule**: `{0} fail {Q}` for any Q.
    The failing computation produces zero on all branches. -/
theorem qhl_fail (Q : α → Effect d) :
    qHoare Effect.zero (QComp.qfail) Q := by
  intro ρ hρ
  -- All branches are 0, so sum is 0. tr(0·ρ) = 0.
  simp only [QComp.qfail, LinearMap.zero_apply, mul_zero, trace_zero, tsum_zero,
    Complex.zero_re, Effect.zero, Matrix.zero_mul]
  exact le_refl 0

/-- Löwner monotonicity of trace: if `(B - A).PosSemidef` and `ρ.PosSemidef`,
    then `tr(A * ρ).re ≤ tr(B * ρ).re`.
    Proof: `tr((B-A)*ρ) = tr(B*ρ) - tr(A*ρ)`, and `tr(PSD * PSD)` has non-negative real part. -/
private theorem lowner_trace_mono
    {A B ρ : Matrix (Fin d) (Fin d) ℂ}
    (hAB : (B - A).PosSemidef) (hρ : ρ.PosSemidef) :
    (A * ρ).trace.re ≤ (B * ρ).trace.re := by
  have h := trace_psd_mul_psd_nonneg (B - A) ρ hAB hρ
  rw [Complex.nonneg_iff] at h
  have hsub : ((B - A) * ρ).trace = (B * ρ).trace - (A * ρ).trace := by
    rw [sub_mul, trace_sub]
  rw [hsub] at h
  simp only [Complex.sub_re] at h
  linarith [h.1]

/-- **Consequence rule**: weaken precondition, strengthen postcondition.

    If `{P} C {Q}` and `P ≤ P'` and `∀ a, Q'(a) ≤ Q(a)`, then `{P'} C {Q'}`. -/
theorem qhl_conseq {P P' : Effect d} {Q Q' : α → Effect d} {C : QComp d α}
    (h : qHoare P C Q)
    (hP : P ≤ P')
    (hQ : ∀ a, Q' a ≤ Q a) :
    qHoare P' C Q' := by
  intro ρ hρ
  have hPC := h ρ hρ
  -- Per-term postcondition weakening
  have hpost : ∀ a, ((Q' a).val * C.branch a ρ).trace.re ≤
      ((Q a).val * C.branch a ρ).trace.re :=
    fun a => lowner_trace_mono (hQ a) (C.branch_psd a ρ hρ)
  -- Precondition weakening
  have hpre : (P.val * ρ).trace.re ≤ (P'.val * ρ).trace.re :=
    lowner_trace_mono hP hρ
  -- Non-negativity and upper bound for PSD * PSD trace
  have hnn : ∀ (E : Effect d) (a : α),
      0 ≤ ((E.val * C.branch a ρ).trace).re :=
    fun E a => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ E.psd (C.branch_psd a ρ hρ))).1
  have him : ∀ (E : Effect d) (a : α),
      ((E.val * C.branch a ρ).trace).im = 0 :=
    fun E a => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ E.psd (C.branch_psd a ρ hρ))).2.symm
  have hbound : ∀ (E : Effect d) (a : α),
      ((E.val * C.branch a ρ).trace).re ≤ (C.branch a ρ).trace.re := by
    intro E a
    have := lowner_trace_mono E.le_one (C.branch_psd a ρ hρ)
    simp at this; exact this
  -- Summability of trace real parts (bounded by summable branch traces)
  have htrace_sum : Summable (fun a => (C.branch a ρ).trace) :=
    (traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap.summable (C.branch_summable ρ)
  have htrace_re_sum : Summable (fun a => (C.branch a ρ).trace.re) :=
    htrace_sum.map Complex.reAddGroupHom Complex.continuous_re
  have hsum_re_Q' : Summable (fun a => ((Q' a).val * C.branch a ρ).trace.re) :=
    .of_nonneg_of_le (fun a => hnn (Q' a) a) (fun a => hbound (Q' a) a) htrace_re_sum
  have hsum_re_Q : Summable (fun a => ((Q a).val * C.branch a ρ).trace.re) :=
    .of_nonneg_of_le (fun a => hnn (Q a) a) (fun a => hbound (Q a) a) htrace_re_sum
  -- Complex summability (im = 0, so equivalent to real summability)
  have hcplx_sum : ∀ (E : α → Effect d),
      Summable (fun a => ((E a).val * C.branch a ρ).trace.re) →
      Summable (fun a => ((E a).val * C.branch a ρ).trace) := by
    intro E hre
    have heq : (fun a => ((E a).val * C.branch a ρ).trace) =
        (fun a => ((((E a).val * C.branch a ρ).trace).re : ℂ)) := by
      funext a; apply Complex.ext <;> simp [him (E a) a]
    rw [heq]; exact Complex.ofRealCLM.summable hre
  -- Main calculation
  calc (∑' a, ((Q' a).val * C.branch a ρ).trace).re
      = ∑' a, ((Q' a).val * C.branch a ρ).trace.re :=
        Complex.re_tsum (hcplx_sum Q' hsum_re_Q')
    _ ≤ ∑' a, ((Q a).val * C.branch a ρ).trace.re :=
        Summable.tsum_le_tsum hpost hsum_re_Q' hsum_re_Q
    _ = (∑' a, ((Q a).val * C.branch a ρ).trace).re :=
        (Complex.re_tsum (hcplx_sum Q hsum_re_Q)).symm
    _ ≤ (P.val * ρ).trace.re := hPC
    _ ≤ (P'.val * ρ).trace.re := hpre

set_option maxHeartbeats 3200000 in
/-- **Sequential composition**: if `{P} C₁ {R}` and `∀ a, {R a} C₂ a {Q}`,
    then `{P} C₁ >>= C₂ {Q}`. -/
theorem qhl_seq {P : Effect d} {R : α → Effect d} {Q : β → Effect d}
    {C₁ : QComp d α} {C₂ : α → QComp d β}
    (h₁ : qHoare P C₁ R)
    (h₂ : ∀ a, qHoare (R a) (C₂ a) Q) :
    qHoare P (QComp.qbind C₁ C₂) Q := by
  intro ρ hρ
  simp only [QComp.qbind, LinearMap.coe_mk, AddHom.coe_mk]
  -- Shorthand: F b a = (C₂ a).branch b (C₁.branch a ρ)
  set F := fun (b : β) (a : α) => (C₂ a).branch b (C₁.branch a ρ) with hF_def
  -- PSD norm ≤ trace.re (from Instrument.lean, now public)
  -- Helper: single branch trace ≤ input trace (sub-TP bound)
  have single_branch_stp : ∀ a b, (F b a).trace.re ≤ (C₁.branch a ρ).trace.re := by
    intro a b
    have h1 := (C₂ a).branch_summable (C₁.branch a ρ)
    have h2 : Summable (fun b' => ((C₂ a).branch b' (C₁.branch a ρ)).trace) :=
      (traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap.summable h1
    have h3 : Summable (fun b' => ((C₂ a).branch b' (C₁.branch a ρ)).trace.re) :=
      h2.map Complex.reAddGroupHom Complex.continuous_re
    calc (F b a).trace.re
        ≤ ∑' b', ((C₂ a).branch b' (C₁.branch a ρ)).trace.re :=
          h3.le_tsum b (fun j _ => trace_re_nonneg_of_psd
            ((C₂ a).branch_psd j _ (C₁.branch_psd a ρ hρ)))
      _ = (∑' b', ((C₂ a).branch b' (C₁.branch a ρ)).trace).re :=
          (Complex.re_tsum h2).symm
      _ ≤ (C₁.branch a ρ).trace.re :=
          (C₂ a).branch_stp (C₁.branch a ρ) (C₁.branch_psd a ρ hρ)
  -- C₁.branch trace.re is summable
  have htrace_C1_sum : Summable (fun a => (C₁.branch a ρ).trace.re) :=
    ((traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap.summable
      (C₁.branch_summable ρ)).map Complex.reAddGroupHom Complex.continuous_re
  -- Summability of F b (for each fixed b)
  have hF_sum : ∀ b, Summable (F b) := by
    intro b
    have hpsd_F : ∀ a, (F b a).PosSemidef :=
      fun a => (C₂ a).branch_psd b _ (C₁.branch_psd a ρ hρ)
    have htrace_F_sum : Summable (fun a => (F b a).trace.re) :=
      .of_nonneg_of_le (fun a => trace_re_nonneg_of_psd (hpsd_F a))
        (fun a => single_branch_stp a b) htrace_C1_sum
    exact psd_summable_of_trace_summable hpsd_F htrace_F_sum
  -- Q(b) * F b is summable (left multiplication preserves summability)
  have hQF_sum : ∀ b, Summable (fun a => (Q b).val * F b a) :=
    fun b => (hF_sum b).mul_left (Q b).val
  -- Push tr(Q(b) * ∑' a, F b a) = ∑' a, tr(Q(b) * F b a)
  have hmul_tsum : ∀ b, (Q b).val * (∑' a, F b a) = ∑' a, (Q b).val * F b a := by
    intro b
    change (LinearMap.mulLeft ℂ (Q b).val) (∑' a, F b a) =
        ∑' a, (LinearMap.mulLeft ℂ (Q b).val) (F b a)
    exact Summable.map_tsum (hF_sum b) _ (map_continuous _)
  have hpush : ∀ b, ((Q b).val * ∑' a, F b a).trace =
      ∑' a, ((Q b).val * F b a).trace := by
    intro b
    rw [hmul_tsum b]
    exact trace_tsum (hQF_sum b)
  have hgoal_rw : (∑' b, ((Q b).val * ∑' a, F b a).trace) =
      ∑' b, ∑' a, ((Q b).val * F b a).trace := by
    congr 1; funext b; exact hpush b
  rw [show (∑' b, ((Q b).val * (∑' (a : α), (C₂ a).branch b (C₁.branch a ρ))).trace).re =
      (∑' b, ((Q b).val * ∑' a, F b a).trace).re from by rfl]
  rw [hgoal_rw]
  -- Non-negativity and imaginary-part vanishing for PSD * PSD trace
  have hnn : ∀ a b, 0 ≤ ((Q b).val * F b a).trace.re :=
    fun a b => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ (Q b).psd
        ((C₂ a).branch_psd b _ (C₁.branch_psd a ρ hρ)))).1
  have him : ∀ a b, ((Q b).val * F b a).trace.im = 0 :=
    fun a b => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ (Q b).psd
        ((C₂ a).branch_psd b _ (C₁.branch_psd a ρ hρ)))).2.symm
  -- Bound: tr(Q(b) * M).re ≤ tr(M).re for PSD M and effect Q
  have hbound : ∀ a b, ((Q b).val * F b a).trace.re ≤ (F b a).trace.re := by
    intro a b
    have := lowner_trace_mono (Q b).le_one ((C₂ a).branch_psd b _ (C₁.branch_psd a ρ hρ))
    simp at this; exact this
  -- Summability of traces for C₂ branches
  have hbranch_sum : ∀ a, Summable (fun b => (C₂ a).branch b (C₁.branch a ρ)) :=
    fun a => (C₂ a).branch_summable (C₁.branch a ρ)
  have htrace_re_branch : ∀ a, Summable (fun b => (F b a).trace.re) := by
    intro a
    exact ((traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap.summable
      (hbranch_sum a)).map Complex.reAddGroupHom Complex.continuous_re
  -- Per-(a,b) summability of real parts
  have hre_sum_b : ∀ a, Summable (fun b => ((Q b).val * F b a).trace.re) :=
    fun a => .of_nonneg_of_le (fun b => hnn a b) (fun b => hbound a b) (htrace_re_branch a)
  -- Complex summability per a (im = 0 → equivalent to real summability)
  have hcplx_sum_b : ∀ a, Summable (fun b => ((Q b).val * F b a).trace) := by
    intro a
    have heq : (fun b => ((Q b).val * F b a).trace) =
        (fun b => ((((Q b).val * F b a).trace).re : ℂ)) := by
      funext b; apply Complex.ext <;> simp [him a b]
    rw [heq]; exact Complex.ofRealCLM.summable (hre_sum_b a)
  -- Inner sum per a: h₂ gives ∑' b, tr(Q(b) * (C₂ a).branch b σ).re ≤ tr(R(a) * σ).re
  have h_inner : ∀ a,
      (∑' b, ((Q b).val * F b a).trace).re ≤
      ((R a).val * C₁.branch a ρ).trace.re :=
    fun a => h₂ a (C₁.branch a ρ) (C₁.branch_psd a ρ hρ)
  -- R(a) trace summability
  have htrace_C1 : Summable (fun a => (C₁.branch a ρ).trace) :=
    (traceLinearMap (Fin d) ℂ ℂ).toContinuousLinearMap.summable (C₁.branch_summable ρ)
  have htrace_re_C1 : Summable (fun a => (C₁.branch a ρ).trace.re) :=
    htrace_C1.map Complex.reAddGroupHom Complex.continuous_re
  have hR_bound : ∀ a, ((R a).val * C₁.branch a ρ).trace.re ≤
      (C₁.branch a ρ).trace.re := by
    intro a
    have := lowner_trace_mono (R a).le_one (C₁.branch_psd a ρ hρ)
    simp at this; exact this
  have hR_nn : ∀ a, 0 ≤ ((R a).val * C₁.branch a ρ).trace.re :=
    fun a => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ (R a).psd (C₁.branch_psd a ρ hρ))).1
  have hR_sum : Summable (fun a => ((R a).val * C₁.branch a ρ).trace.re) :=
    .of_nonneg_of_le hR_nn hR_bound htrace_re_C1
  have hR_im : ∀ a, ((R a).val * C₁.branch a ρ).trace.im = 0 :=
    fun a => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ (R a).psd (C₁.branch_psd a ρ hρ))).2.symm
  have hR_cplx_sum : Summable (fun a => ((R a).val * C₁.branch a ρ).trace) := by
    have heq : (fun a => ((R a).val * C₁.branch a ρ).trace) =
        (fun a => ((((R a).val * C₁.branch a ρ).trace).re : ℂ)) := by
      funext a; apply Complex.ext <;> simp [hR_im a]
    rw [heq]; exact Complex.ofRealCLM.summable hR_sum
  -- Outer sum summability
  have houter_nn : ∀ a, 0 ≤ (∑' b, ((Q b).val * F b a).trace).re := by
    intro a; rw [Complex.re_tsum (hcplx_sum_b a)]; exact tsum_nonneg (fun b => hnn a b)
  have houter_re_sum : Summable (fun a =>
      (∑' b, ((Q b).val * F b a).trace).re) :=
    .of_nonneg_of_le houter_nn h_inner hR_sum
  have houter_cplx_sum : Summable (fun a =>
      ∑' b, ((Q b).val * F b a).trace) := by
    have him_sum : ∀ a, (∑' b, ((Q b).val * F b a).trace).im = 0 := by
      intro a; rw [Complex.im_tsum (hcplx_sum_b a)]
      have : (fun b => ((Q b).val * F b a).trace.im) = fun _ => (0 : ℝ) :=
        funext (fun b => him a b)
      rw [this, tsum_zero]
    have heq : (fun a => ∑' b, ((Q b).val * F b a).trace) =
        (fun a => (((∑' b, ((Q b).val * F b a).trace).re : ℂ))) := by
      funext a; apply Complex.ext <;> simp [him_sum a]
    rw [heq]; exact Complex.ofRealCLM.summable houter_re_sum
  -- Joint summability for Fubini (reduce to real via im = 0)
  -- First, real-valued joint summability
  have hjoint_re : Summable (Function.uncurry fun a b =>
      ((Q b).val * F b a).trace.re) := by
    have : (Function.uncurry fun a b => ((Q b).val * F b a).trace.re) =
        (fun p : α × β => ((Q p.2).val * F p.2 p.1).trace.re) := by
      funext ⟨a, b⟩; rfl
    rw [this, summable_prod_of_nonneg (fun p => hnn p.1 p.2)]
    refine ⟨fun a => hre_sum_b a, ?_⟩
    have : (fun a => ∑' b, ((Q b).val * F b a).trace.re) =
        (fun a => (∑' b, ((Q b).val * F b a).trace).re) := by
      funext a; exact (Complex.re_tsum (hcplx_sum_b a)).symm
    rw [this]; exact houter_re_sum
  -- Lift to complex summability
  have hjoint : Summable (Function.uncurry fun a b =>
      ((Q b).val * F b a).trace) := by
    have heq : (Function.uncurry fun a b => ((Q b).val * F b a).trace) =
        (fun p => ((((Q p.2).val * F p.2 p.1).trace).re : ℂ)) := by
      funext ⟨a, b⟩; apply Complex.ext <;> simp [him a b]
    rw [heq]; exact Complex.ofRealCLM.summable hjoint_re
  -- Per-b summability: ∀ b, Summable (fun a => ...)
  have hb_sum : ∀ b, Summable (fun a => ((Q b).val * F b a).trace) := by
    intro b
    have heq : (fun a => ((Q b).val * F b a).trace) =
        (fun a => ((((Q b).val * F b a).trace).re : ℂ)) := by
      funext a; apply Complex.ext <;> simp [him a b]
    rw [heq]
    exact Complex.ofRealCLM.summable
      (.of_nonneg_of_le (fun a => hnn a b) (fun a => hbound a b)
        (.of_nonneg_of_le
          (fun a => trace_re_nonneg_of_psd ((C₂ a).branch_psd b _ (C₁.branch_psd a ρ hρ)))
          (fun a => single_branch_stp a b)
          htrace_C1_sum))
  -- Per-a summability: ∀ a, Summable (fun b => ...) (already hcplx_sum_b)
  -- ∑' b a, g b a = ∑' a b, g b a (Fubini swap)
  rw [hjoint.tsum_comm' hcplx_sum_b hb_sum]
  -- Final chain
  calc (∑' a, ∑' b, ((Q b).val * F b a).trace).re
      = ∑' a, (∑' b, ((Q b).val * F b a).trace).re :=
        Complex.re_tsum houter_cplx_sum
    _ ≤ ∑' a, ((R a).val * C₁.branch a ρ).trace.re :=
        Summable.tsum_le_tsum h_inner houter_re_sum hR_sum
    _ = (∑' a, ((R a).val * C₁.branch a ρ).trace).re :=
        (Complex.re_tsum hR_cplx_sum).symm
    _ ≤ (P.val * ρ).trace.re := h₁ ρ hρ

/-! ## Gate Rules -/

set_option maxHeartbeats 400000 in
/-- **Unitary rule**: `{U†QU} unitaryChannel(U) {fun () => Q}`.

    The Heisenberg-picture precondition is `U† Q U`. -/
theorem qhl_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) (Q : Effect d) :
    ∃ (P : Effect d), P.val = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q.val * (U : Matrix (Fin d) (Fin d) ℂ) ∧
    qHoare P (UnitaryChannel.unitaryChannel U) (fun () => Q) := by
  set Uv := (U : Matrix (Fin d) (Fin d) ℂ)
  have hUU : Uvᴴ * Uv = 1 := by
    have := UnitaryGroup.star_mul_self U
    rwa [star_eq_conjTranspose] at this
  have hconj : Uvᴴᴴ = Uv := conjTranspose_conjTranspose Uv
  have hpsd : (Uvᴴ * Q.val * Uv).PosSemidef := by
    have h := Q.psd.mul_mul_conjTranspose_same Uvᴴ
    rwa [hconj] at h
  have hle : (1 - Uvᴴ * Q.val * Uv).PosSemidef := by
    have hsub : 1 - Uvᴴ * Q.val * Uv = Uvᴴ * (1 - Q.val) * Uv := by
      rw [mul_sub, sub_mul, mul_one, hUU]
    rw [hsub]
    have h := Q.le_one.mul_mul_conjTranspose_same Uvᴴ
    rwa [hconj] at h
  refine ⟨⟨Uvᴴ * Q.val * Uv, hpsd, hle⟩, rfl, ?_⟩
  intro ρ hρ
  simp only [UnitaryChannel.unitaryChannel]
  rw [tsum_eq_single () (fun b hb => absurd rfl hb)]
  simp only [UnitaryChannel.conjugate_apply]
  -- Goal: (Q.val * (Uv * ρ * Uvᴴ)).trace.re ≤ (Uvᴴ * Q.val * Uv * ρ).trace.re
  -- These are equal by trace cyclicity
  -- Trace cyclicity: tr(Q * U * ρ * U†) = tr(U† * Q * U * ρ)
  have htrace_eq : (Q.val * (Uv * ρ * Uvᴴ)).trace = (Uvᴴ * Q.val * Uv * ρ).trace := by
    conv_lhs => rw [show Uv * ρ * Uvᴴ = Uv * (ρ * Uvᴴ) from mul_assoc ..]
    rw [← mul_assoc Q.val, ← mul_assoc (Q.val * Uv)]
    rw [trace_mul_cycle]
    simp only [mul_assoc]
  rw [htrace_eq]

/-- Helper: `M† Q M` is PSD when Q is PSD. -/
theorem conj_psd (M Q : Matrix (Fin d) (Fin d) ℂ) (hQ : Q.PosSemidef) :
    (Mᴴ * Q * M).PosSemidef := by
  have h := hQ.mul_mul_conjTranspose_same Mᴴ
  rwa [conjTranspose_conjTranspose] at h

/-- Helper: `∑ M_a† Q(a) M_a ≤ I` when Q(a) ≤ I and ∑ M†M = I. -/
theorem meas_precond_le_one [Fintype α]
    (M : Measurement.MeasurementOps d α) (Q : α → Effect d) :
    (1 - ∑ a, (M.op a)ᴴ * (Q a).val * M.op a).PosSemidef := by
  -- 1 - ∑ M†QM = ∑ M†M - ∑ M†QM = ∑ (M†M - M†QM) = ∑ M†(I-Q)M
  suffices h : 1 - ∑ a, (M.op a)ᴴ * (Q a).val * M.op a =
      ∑ a, (M.op a)ᴴ * (1 - (Q a).val) * M.op a by
    rw [h]; exact posSemidef_sum _ (fun a _ => conj_psd _ _ (Q a).le_one)
  conv_lhs => rw [← M.completeness]
  rw [← Finset.sum_sub_distrib]
  congr 1; funext a
  simp only [mul_sub, sub_mul, mul_one]

set_option maxHeartbeats 800000 in
/-- **Measurement rule**: if `{E_a} ≤ {Q(a)}` then `{∑ E_a} measure {Q}`.

    For a measurement with operators M_a, the precondition is the sum of
    Heisenberg-transformed effects: `∑_a M_a† Q(a) M_a`. -/
theorem qhl_meas [Fintype α] (M : Measurement.MeasurementOps d α)
    (Q : α → Effect d) :
    qHoare
      ⟨∑ a, (M.op a)ᴴ * (Q a).val * M.op a,
       posSemidef_sum _ (fun a _ => conj_psd _ _ (Q a).psd),
       meas_precond_le_one M Q⟩
      (Measurement.measureOps M)
      Q := by
  intro ρ hρ
  simp only [Measurement.measureOps]
  rw [tsum_fintype]
  -- Rewrite each term using trace cyclicity
  have htrace_cyc : ∀ a, ((Q a).val * (M.op a * ρ * (M.op a)ᴴ)).trace =
      ((M.op a)ᴴ * (Q a).val * M.op a * ρ).trace := by
    intro a
    conv_lhs =>
      rw [show M.op a * ρ * (M.op a)ᴴ = M.op a * (ρ * (M.op a)ᴴ) from mul_assoc ..]
    rw [← mul_assoc (Q a).val, ← mul_assoc ((Q a).val * M.op a), trace_mul_cycle]
    simp only [mul_assoc]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [htrace_cyc]
  -- Collect the sum: ∑ tr(M†QM * ρ) = tr((∑ M†QM) * ρ)
  rw [← trace_sum, ← Finset.sum_mul]

/-! ## Frame Rule -/

-- Helper: 1 - P ⊗ₖ I = (1 - P) ⊗ₖ I
private theorem one_sub_kronecker_one {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (1 : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) -
      TensorProduct.kronecker A (1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
    TensorProduct.kronecker (1 - A) 1 := by
  rw [TensorProduct.kronecker_sub_left, TensorProduct.kronecker_one_one]

/-- **Frame rule**: local action on first register preserves identity on second.

    If `{P} C {Q}` on dimension d₁, then
    `{P ⊗ I} localOp₁(C) {fun a => Q(a) ⊗ I}` on dimension d₁ × d₂.

    This is the quantum analogue of the classical frame rule in separation logic. -/
@[deprecated "qHoare_frame_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qhl_frame {d₁ d₂ : ℕ} {P : Effect d₁} {Q : α → Effect d₁}
    {C : QComp d₁ α}
    (hC : ∀ a, IsCPMap (C.branch a))
    (h : @qHoare d₁ α P C Q) :
    @qHoare (d₁ * d₂) α
      ⟨TensorProduct.kronecker P.val (1 : Matrix (Fin d₂) (Fin d₂) ℂ),
       kronecker_posSemidef P.psd Matrix.PosSemidef.one,
       by rw [one_sub_kronecker_one]; exact kronecker_posSemidef P.le_one Matrix.PosSemidef.one⟩
      (TensorProduct.localOp₁ C hC)
      (fun a => ⟨TensorProduct.kronecker (Q a).val 1,
        kronecker_posSemidef (Q a).psd Matrix.PosSemidef.one,
        by rw [one_sub_kronecker_one]; exact kronecker_posSemidef (Q a).le_one Matrix.PosSemidef.one⟩) := by
  intro ρ hρ
  have hblock_psd : ∀ k, (TensorProduct.extractBlock ρ k k).PosSemidef :=
    TensorProduct.extractBlock_diag_psd ρ hρ
  -- Rewrite using trace block decomposition lemmas from TensorProduct
  simp_rw [TensorProduct.trace_kronecker_one_mul_localOp₁]
  have hnn_term : ∀ a (k : Fin d₂),
      0 ≤ ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace.re :=
    fun a k => (Complex.nonneg_iff.mp
      (trace_psd_mul_psd_nonneg _ _ (Q a).psd (C.branch_psd a _ (hblock_psd k)))).1
  have hsum_a : ∀ (k : Fin d₂), Summable (fun a =>
      ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace.re) := by
    intro k
    exact .of_nonneg_of_le (fun a => hnn_term a k) (fun a => by
      have := lowner_trace_mono (Q a).le_one (C.branch_psd a _ (hblock_psd k))
      simp at this; exact this) (trace_re_summable (C.branch_summable _))
  have hcplx_k : ∀ (k : Fin d₂), Summable (fun a =>
      ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace) := by
    intro k
    have him : ∀ a, ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace.im = 0 :=
      fun a => (Complex.nonneg_iff.mp
        (trace_psd_mul_psd_nonneg _ _ (Q a).psd (C.branch_psd a _ (hblock_psd k)))).2.symm
    have heq : (fun a => ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace) =
        (fun a => ((((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace).re : ℂ)) := by
      funext a; apply Complex.ext <;> simp [him a]
    rw [heq]; exact Complex.ofRealCLM.summable (hsum_a k)
  have hcplx_outer : Summable (fun a =>
      ∑ k : Fin d₂, ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace) :=
    summable_sum (fun k _ => hcplx_k k)
  rw [Complex.re_tsum hcplx_outer]
  simp_rw [show ∀ a, (∑ k, ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace).re =
    ∑ k, ((Q a).val * C.branch a (TensorProduct.extractBlock ρ k k)).trace.re from
    fun a => map_sum Complex.reAddGroupHom _ _]
  rw [Summable.tsum_finsetSum (fun k _ => hsum_a k)]
  rw [TensorProduct.trace_kronecker_one_mul,
    show (∑ k, (P.val * TensorProduct.extractBlock ρ k k).trace).re =
      ∑ k, (P.val * TensorProduct.extractBlock ρ k k).trace.re from
      map_sum Complex.reAddGroupHom _ _]
  exact Finset.sum_le_sum fun k _ => by
    have h_block := h (TensorProduct.extractBlock ρ k k) (hblock_psd k)
    rw [Complex.re_tsum] at h_block
    · exact h_block
    · exact hcplx_k k

/-! ## Derived Rules -/

/-- Reflexivity for Effect.le: every effect is ≤ itself. -/
theorem Effect.le_refl' (E : Effect d) : E ≤ E := by
  show (E.val - E.val).PosSemidef
  simp only [sub_self]
  exact Matrix.PosSemidef.zero

/-- **Weakening**: if `{P} C {Q}` and `P ≤ P'`, then `{P'} C {Q}`. -/
theorem qhl_weaken {P P' : Effect d} {Q : α → Effect d} {C : QComp d α}
    (h : qHoare P C Q) (hP : P ≤ P') :
    qHoare P' C Q :=
  qhl_conseq h hP (fun a => Effect.le_refl' _)

/-- **Strengthening postcondition**: if `{P} C {Q}` and `Q' ≤ Q`, then `{P} C {Q'}`. -/
theorem qhl_strengthen_post {P : Effect d} {Q Q' : α → Effect d} {C : QComp d α}
    (h : qHoare P C Q) (hQ : ∀ a, Q' a ≤ Q a) :
    qHoare P C Q' :=
  qhl_conseq h (Effect.le_refl' _) hQ

set_option maxHeartbeats 800000 in
/-- **Deterministic unitary** has precondition = transformed postcondition.
    Specialized form for the common case where we compose multiple unitaries. -/
theorem qhl_unitary_compose (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (Q : Effect d) : ∃ (P : Effect d),
    P.val = (U : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ)ᴴ * Q.val *
      (V : Matrix _ _ ℂ) * (U : Matrix _ _ ℂ) ∧
    qHoare P
      (QComp.qbind (UnitaryChannel.unitaryChannel U)
        (fun _ => UnitaryChannel.unitaryChannel V))
      (fun () => Q) := by
  -- Rewrite bind as single unitary channel V*U
  rw [UnitaryChannel.unitaryChannel_compose]
  -- Apply qhl_unitary to V*U
  obtain ⟨P, hPval, hP⟩ := qhl_unitary (V * U) Q
  refine ⟨P, ?_, hP⟩
  rw [hPval]
  simp only [UnitaryGroup.mul_val, conjTranspose_mul, mul_assoc]

/-! ## Weakest Precondition -/

/-- Weakest precondition transformer for a QComp program.
    `wp(C, Q)(ρ) = ∑'_a tr(Q(a) * C.branch(a)(ρ))`. -/
def wp (C : QComp d α) (Q : α → Effect d) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑' a, ((Q a).val * C.branch a ρ).trace

/-- The qHL judgment is equivalent to `wp(C, Q) ≤ P` pointwise on PSD inputs. -/
theorem qHoare_iff_wp (P : Effect d) (C : QComp d α) (Q : α → Effect d) :
    qHoare P C Q ↔
    ∀ ρ, ρ.PosSemidef → (wp C Q ρ).re ≤ (P.val * ρ).trace.re := by
  simp [qHoare, wp]

end CatCrypt.Quantum.QHL
